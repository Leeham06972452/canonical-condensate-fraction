import BoseEinstein.ExchangeFillingMixedArmColumns
import BoseEinstein.ExchangeFillingOutputGridReadout

/-! Bounded position readout after mixing the occupation spectator columns. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns
open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

private theorem summable_exchangeFilling_positionColumns
    {L : SideLength} {v : Interaction} {n : ℕ} {I : Type*}
    (f : I → hilbertFormDomain ⟨n, L⟩ v) (hf : Summable (fun i ↦ ‖f i‖ ^ 2))
    (G : Configuration ⟨n, L⟩ → ℝ) (hG : Measurable G) (hG₀ : ∀ x, 0 ≤ G x)
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ x, G x ≤ D) :
    Summable (fun i ↦ ∫ x, G x * ‖(formEmbedding ⟨n, L⟩ v (f i)).val x‖ ^ 2) := by
  let b : Box := ⟨n, L⟩
  let z (i : I) := (formEmbedding b v (f i)).val
  have hz : Summable (fun i ↦ ‖z i‖ ^ 2) :=
    scatteringTrial_summable_map_normSq f hf (formEmbedding b v)
  apply (hz.mul_left D).of_nonneg_of_le
  · exact fun i ↦ integral_nonneg (fun x ↦ mul_nonneg (hG₀ x) (sq_nonneg _))
  · intro i
    have hInt := integrable_weighted_norm_sq G hG hG₀ hBound (z i)
    have hConst := integrable_weighted_norm_sq (fun _ : Configuration b ↦ D) measurable_const
      (fun _ ↦ hD) (fun _ ↦ le_rfl) (z i)
    have hLe := integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hBound x) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp (z i))
    rw [Lp.toLp_coeFn] at hNorm
    rw [integral_const_mul, ← hNorm] at hLe
    exact hLe

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A bounded symmetric position test of any number sector is exactly the
Gibbs-weighted test of the original spectator columns in that sector. -/
theorem exchangeFillingFockOfMixedColumns_weightedPositionTest
    {L : SideLength} {v : Interaction} {I : ℕ → Type} {J : ∀ n, I n → Type}
    (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v)
    (hf : ∀ n i, Summable (fun j ↦ ‖f n i j‖ ^ 2))
    (hForm : ∀ n, Summable fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn w f n z‖ ^ 2)
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n) * (n : ℝ)))
    (n : ℕ) (G : Configuration ⟨n, L⟩ → ℝ) (hG : Measurable G) (h₀ : ∀ x, 0 ≤ G x)
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ x, G x ≤ D)
    (hSym : ∀ σ : Equiv.Perm (Fin n), ∀ x, G (relabelConfiguration ⟨n, L⟩ σ x) = G x) :
    let U := exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn w f) hForm hMass hNumber
    (if hn : 0 < U.numberWeight n then U.numberWeight n * ∑' i, (U.sector n hn).weight i *
      ∫ x, G x * ‖(formEmbedding ⟨n, L⟩ v ((U.sector n hn).state i)).val x‖ ^ 2 else 0) =
      ∑' i, w n i * ∑' j, ∫ x, G x * ‖(formEmbedding ⟨n, L⟩ v (f n i j)).val x‖ ^ 2 := by
  intro U
  let b : Box := ⟨n, L⟩
  let g := exchangeFillingMixedArmColumn w f
  have h := exchangeFillingFockOfColumns_weightedPositionTest g hForm hMass hNumber n G hG h₀ hBound hSym
  refine h.trans ?_
  let P (i : I n) (j : J n i) := ∫ x, G x * ‖(formEmbedding b v (f n i j)).val x‖ ^ 2
  let H (z : Σ i, J n i) := ∫ x, G x * ‖(formEmbedding b v (g n z)).val x‖ ^ 2
  have hRow (z : Σ i, J n i) : H z = w n z.1 * P z.1 z.2 := by
    let q := (formEmbedding b v (f n z.1 z.2)).val
    let a : ℂ := Real.sqrt (w n z.1)
    have hWave : (formEmbedding b v (g n z)).val = a • q := by
      change (formEmbedding b v (a • f n z.1 z.2)).val = _
      rw [map_smul]
      rfl
    have hA : ‖a‖ ^ 2 = w n z.1 := by
      dsimp [a]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n z.1)]
    unfold H P
    rw [hWave, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a q] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hA]
    ring
  change (∑' z, H z) = _
  have hH : Summable H := summable_exchangeFilling_positionColumns (g n) (hForm n) G hG h₀ hD hBound
  rw [tsum_congr hRow, (hH.congr hRow).tsum_sigma' (fun i ↦
    (summable_exchangeFilling_positionColumns (f n i) (hf n i) G hG h₀ hD hBound).mul_left (w n i))]
  apply tsum_congr
  intro i
  change (∑' j : J n i, w n i * P i j) = w n i * ∑' j, P i j
  rw [tsum_mul_left]

end
end BoseEinstein

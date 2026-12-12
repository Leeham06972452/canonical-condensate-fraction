import BoseEinstein.ExchangeFillingOccupationColumnPairEnergy
import BoseEinstein.ExchangeFillingMixedArmColumns
import BoseEinstein.ExchangeFillingOutputPairReadout

/-! Actual pair energy of a Gibbs-weighted mixture of spectator columns. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

private theorem summable_exchangeFilling_pairEnergyColumns {L : SideLength} {v : Interaction}
    {n : ℕ} {I : Type*} (f : I → hilbertFormDomain ⟨n, L⟩ v) (hf : Summable (fun i ↦ ‖f i‖ ^ 2)) :
    Summable (fun i ↦ ∫ x, v.pairEnergy ⟨n, L⟩ x * ‖(formEmbedding ⟨n, L⟩ v (f i)).val x‖ ^ 2) := by
  let b : Box := ⟨n, L⟩
  let P := v.pairEnergy b
  obtain ⟨D, hD, hBound⟩ := v.pairEnergy_bounded b
  have hP := v.measurable_pairEnergy b
  have hP₀ := v.pairEnergy_nonneg b
  let z (i : I) := (formEmbedding b v (f i)).val
  have hz : Summable (fun i ↦ ‖z i‖ ^ 2) :=
    scatteringTrial_summable_map_normSq f hf (formEmbedding b v)
  apply (hz.mul_left D).of_nonneg_of_le
  · exact fun i ↦ integral_nonneg (fun x ↦ mul_nonneg (hP₀ x) (sq_nonneg _))
  · intro i
    have hInt := integrable_weighted_norm_sq P hP hP₀ hBound (z i)
    have hConst := integrable_weighted_norm_sq (fun _ : Configuration b ↦ D) measurable_const
      (fun _ ↦ hD) (fun _ ↦ le_rfl) (z i)
    have hLe := integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hBound x) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp (z i))
    rw [Lp.toLp_coeFn] at hNorm
    rw [integral_const_mul, ← hNorm] at hLe
    exact hLe

set_option maxHeartbeats 1800000 in
/-- The spectral Fock trial assembled from the actual mixed columns has
exact pair energy equal to the Gibbs-weighted sum of their pair energies. -/
theorem exchangeFillingFockOfMixedColumns_pairEnergyMean
    {L : SideLength} {v : Interaction} {I : ℕ → Type} {J : ∀ n, I n → Type}
    [∀ n, Countable (Σ i, J n i)]
    (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (f : ∀ n i, J n i → hilbertFormDomain ⟨n, L⟩ v)
    (hf : ∀ n i, Summable (fun j ↦ ‖f n i j‖ ^ 2))
    (hForm : ∀ n, Summable fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn w f n z‖ ^ 2)
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn w f n) * (n : ℝ))) :
    (exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn w f) hForm hMass hNumber).pairEnergyMean =
      ∑' n, ∑' i, w n i * ∑' j, ∫ x, v.pairEnergy ⟨n, L⟩ x *
        ‖(formEmbedding ⟨n, L⟩ v (f n i j)).val x‖ ^ 2 := by
  unfold FockSpectralTrial.pairEnergyMean
  apply tsum_congr
  intro n
  let b : Box := ⟨n, L⟩
  let g := exchangeFillingMixedArmColumn w f
  let U := exchangeFillingFockOfColumns g hForm hMass hNumber
  let P := v.pairEnergy b
  obtain ⟨D, _, hD⟩ := v.pairEnergy_bounded b
  have h := exchangeFillingFockOfColumns_weightedPositionTest g hForm hMass hNumber n P
    (v.measurable_pairEnergy b) (v.pairEnergy_nonneg b) hD (v.pairEnergy_relabel b)
  change U.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean) n = _
  refine h.trans ?_
  let G (i : I n) (j : J n i) := ∫ x, P x * ‖(formEmbedding b v (f n i j)).val x‖ ^ 2
  let H (z : Σ i, J n i) := ∫ x, P x * ‖(formEmbedding b v (g n z)).val x‖ ^ 2
  have hPair (z : Σ i, J n i) : H z = w n z.1 * G z.1 z.2 := by
    let q := (formEmbedding b v (f n z.1 z.2)).val
    let a : ℂ := Real.sqrt (w n z.1)
    have hWave : (formEmbedding b v (g n z)).val = a • q := by
      change (formEmbedding b v (a • f n z.1 z.2)).val = _
      rw [map_smul]
      rfl
    have hA : ‖a‖ ^ 2 = w n z.1 := by
      dsimp [a]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n z.1)]
    unfold H G
    rw [hWave, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a q] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hA]
    ring
  change (∑' z, H z) = _
  have hH : Summable H := summable_exchangeFilling_pairEnergyColumns (g n) (hForm n)
  rw [tsum_congr hPair, (hH.congr hPair).tsum_sigma' (fun i ↦
    (summable_exchangeFilling_pairEnergyColumns (f n i) (hf n i)).mul_left (w n i))]
  simp only [tsum_mul_left, G, P, b]

end
end BoseEinstein

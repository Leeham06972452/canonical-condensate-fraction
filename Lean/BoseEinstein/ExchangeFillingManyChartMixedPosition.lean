import BoseEinstein.ExchangeFillingManyChartMixedGridCount
import BoseEinstein.ExchangeFillingMixedPositionMoment

/-! Position observables of the actual auxiliary occupation-column mixture. -/
namespace BoseEinstein

open MeasureTheory

/-- Mean of a position test in the original spectral ensemble. -/
noncomputable def SectorSpectralTrial.positionMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (G : Configuration b → ℝ) : ℝ :=
  ∑' i : s.Index, s.weight i * ∫ x : Configuration b, G x * ‖(formEmbedding b v (s.state i)).val x‖ ^ 2

namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

open private exchangeMixedOccupationLabel_count_le from BoseEinstein.ExchangeFillingMixedOccupationMass
open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

/-- A test on one selected arm of a fixed native occupation block. -/
def auxiliaryOccupationPositionTest {N : ℕ} (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (c : C) (d : Bool) (G : ∀ n, Configuration ⟨n, M⟩ → ℝ)
    (k : ExchangeOccupations S (Fintype.card (Fin N))) : ℝ :=
  ∫ x : ExchangeSectorPositions (outputTorus L M) k.val,
    G (k.val (some (c,d))) (x (some (c,d))) * ‖(W k).val x‖ ^ 2
      ∂(exchangeSectorMeasure μ k.val)

set_option maxHeartbeats 2500000 in
/-- The same columns used for the exact entropy probes read every symmetric
positive position test bounded by an integrable number moment. -/
theorem auxiliaryMixedColumns_weightedPositionExpectation
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : Interaction)
    (G : ∀ n, Configuration ⟨n, M⟩ → ℝ) (hG : ∀ n, Measurable (G n))
    (hG₀ : ∀ n x, 0 ≤ G n x) (Glim : ℕ → ℝ) (hLim₀ : ∀ n, 0 ≤ Glim n)
    (hLim : Monotone Glim) (hB : ∀ n x, G n x ≤ Glim n)
    (hSym : ∀ n (σ : Equiv.Perm (Fin n)) x, G n (relabelConfiguration ⟨n, M⟩ σ x) = G n x)
    (hMoment : Summable (fun i ↦ p i * Glim (N i))) :
    let s : S := some (c, d)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type} [∀ n z, Countable (J n z)],
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖D n z j‖ ^ 2)) →
      let w (n : ℕ) (z : F n) := p z.val.1
      let g := exchangeFillingMixedArmColumn w D
      ∀ (hForm : ∀ n, Summable (fun j ↦ ‖g n j‖ ^ 2))
        (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (g n)) 1)
        (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ))),
      let out : FockSpectralTrial M v := exchangeFillingFockOfColumns g hForm hMass hNumber
      (∑' n, out.weightedSectorObservable (fun m t ↦ t.positionMean (G m)) n) =
        ∑' i, p i * ∑' k, auxiliaryOccupationPositionTest (W i) c d G k := by
  intro s F K _ J _ A B D hD hRows w g hForm hMass hNumber out
  let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
  let Q (z : Z) := auxiliaryOccupationPositionTest (W z.1) c d G z.2
  have hOcc (z : Z) : 0 ≤ Q z ∧ Q z ≤ Glim (N z.1) * ‖W z.1 z.2‖ ^ 2 := by
    let u := (W z.1 z.2).val
    let A' (x : ExchangeSectorPositions (outputTorus L M) z.2.val) := G (z.2.val s) (x s)
    have hA : Measurable A' := (hG _).comp (measurable_pi_apply s)
    have hB' (x : ExchangeSectorPositions (outputTorus L M) z.2.val) : A' x ≤ Glim (N z.1) :=
      (hB _ _).trans (hLim (exchangeMixedOccupationLabel_count_le N s z))
    refine ⟨integral_nonneg (fun x ↦ mul_nonneg (hG₀ _ (x s)) (sq_nonneg _)), ?_⟩
    have hInt := integrable_weighted_norm_sq A' hA (fun x ↦ hG₀ _ (x s)) hB' u
    have hConst := integrable_weighted_norm_sq (fun _ ↦ Glim (N z.1))
      measurable_const (fun _ ↦ hLim₀ _) (fun _ ↦ le_rfl) u
    have hLe := integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hB' x) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hNorm
    rw [integral_const_mul, ← hNorm] at hLe
    exact hLe
  have hColumn (n : ℕ) (z : F n) : Q z.val =
      ∑' j, ∫ x, G n x * ‖(formEmbedding ⟨n, M⟩ v (D n z j)).val x‖ ^ 2 := by
    rcases z with ⟨z, rfl⟩
    have h := integral_exchangeSectorArmWave_eq_sum_column_position μ z.2.val s (W z.1 z.2).val
      (A (z.2.val s)) (B (z.2.val s) ⟨z, rfl⟩) (G _) (hG _) (hG₀ _) (hB _)
    exact h.trans (tsum_congr (fun j ↦ by rw [hD]; rfl))
  trans (∑' n, ∑' z : F n, p z.val.1 * Q z.val)
  · apply tsum_congr
    intro n
    have h := exchangeFillingFockOfMixedColumns_weightedPositionTest w (fun _ z ↦ hp z.val.1)
      D hRows hForm hMass hNumber n (G n) (hG n) (hG₀ n) (hLim₀ n) (hB n) (hSym n)
    exact h.trans (tsum_congr (fun z ↦ congrArg (p z.val.1 * ·) (hColumn n z).symm))
  exact tsum_exchangeFillingMixedArmFiber_positionMoment μ N s p hp (fun i ↦ Glim (N i))
    (fun i ↦ hLim₀ (N i)) hMoment W hW Q (fun z ↦ (hOcc z).1) (fun z ↦ (hOcc z).2)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

import BoseEinstein.ExchangeFillingMixedOccupationMass
import BoseEinstein.ExchangeFillingIdealGibbsNativeInput

/-! Exact reindexing of bounded-per-particle position counts across the Gibbs mixture. -/
namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]

set_option maxHeartbeats 1400000 in
/-- The selected-arm number grouping preserves the full weighted position sum,
with summability provided by the actual occupation norm and total first moment. -/
theorem tsum_exchangeFillingMixedArmFiber_position
    {I : Type*} (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
    (N : I → ℕ) (s : S) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hNumber : Summable (fun i ↦ p i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ)
    (hW : ∀ i, ‖W i‖ = 1)
    (A : ExchangeMixedOccupationLabel (S := S) N → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (h₀ : ∀ z, 0 ≤ A z)
    (hD' : ∀ z, A z ≤ D * (N z.1 : ℝ) * ‖W z.1 z.2‖ ^ 2) :
    (∑' n, ∑' z : ExchangeMixedArmFiber N s n, p z.val.1 * A z.val) =
      ∑' i, p i * ∑' k, A ⟨i, k⟩ := by
  let Z := ExchangeMixedOccupationLabel (S := S) N
  let key (z : Z) := z.2.val s
  let Q (z : Z) := p z.1 * A z
  let R (z : Z) := (D * (p z.1 * (N z.1 : ℝ))) * ‖W z.1 z.2‖ ^ 2
  have hOcc (i : I) : HasSum (fun k ↦ ‖W i k‖ ^ 2) 1 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hW i, one_pow] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W i)
  have hRow (i : I) : HasSum (fun k ↦ R ⟨i, k⟩) (D * (p i * (N i : ℝ))) := by
    simpa only [mul_one] using (hOcc i).mul_left (D * (p i * (N i : ℝ)))
  have hR₀ (z : Z) : 0 ≤ R z := mul_nonneg (mul_nonneg hD (mul_nonneg (hp _) (Nat.cast_nonneg _))) (sq_nonneg _)
  have hR : Summable R := (summable_sigma_of_nonneg hR₀).mpr
    ⟨fun i ↦ (hRow i).summable, (hNumber.mul_left D).congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hQ : Summable Q := hR.of_nonneg_of_le (fun z ↦ mul_nonneg (hp _) (h₀ z)) (fun z ↦ by
    calc
      _ ≤ p z.1 * (D * (N z.1 : ℝ) * ‖W z.1 z.2‖ ^ 2) := mul_le_mul_of_nonneg_left (hD' z) (hp z.1)
      _ = _ := by unfold R; ring)
  calc
    _ = ∑' z : Z, Q z := (hQ.hasSum.tsum_fiberwise key).tsum_eq
    _ = ∑' i, ∑' k, (p i * A ⟨i, k⟩) := hQ.tsum_sigma
    _ = _ := tsum_congr (fun i ↦ tsum_mul_left)

theorem tsum_exchangeFillingIdealGibbsInput_physical_position
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (M : SideLength)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (G : s.Index → ℝ) (hG : ∀ i, 0 ≤ G i)
    (hSum : Summable (fun i ↦ s.weight i * G i)) :
    (∑' q : s.Index × (ℕ × ExcitedOccupation),
      (s.weight q.1 * displacedThermalWeight M β u q.2) * G q.1) = ∑' i, s.weight i * G i := by
  have h := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (s.weight_nonneg i) (hG i))
    (fun j ↦ (displacedThermalWeight_pos M β u j).le) hSum.hasSum (displacedThermalWeight_hasSum M hβ hu)
  refine (tsum_congr (fun q ↦ ?_)).trans (h.tsum_eq.trans (mul_one _))
  ring

theorem summable_exchangeFillingIdealGibbsInput_totalNumber
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (M : SideLength)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun q : s.Index × (ℕ × ExcitedOccupation) ↦ s.weight q.1 * displacedThermalWeight M β u q.2 *
      ((b.particles + idealExchangeInputNumber q.2 : ℕ) : ℝ)) := by
  refine (summable_exchangeFillingIdealGibbsInput_totalNumber_sq s M hβ hu).of_nonneg_of_le
    (fun q ↦ mul_nonneg (mul_nonneg (s.weight_nonneg q.1) (displacedThermalWeight_pos M β u q.2).le)
      (Nat.cast_nonneg _)) ?_
  intro q
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (s.weight_nonneg q.1) (displacedThermalWeight_pos M β u q.2).le)
  let n := b.particles + idealExchangeInputNumber q.2
  change (n : ℝ) ≤ (n : ℝ) ^ 2
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)

end
end BoseEinstein

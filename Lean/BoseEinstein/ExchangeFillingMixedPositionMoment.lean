import BoseEinstein.ExchangeFillingUpperMixedPlateauWeight

/-! Regrouping positive position expectations with a summable number moment. -/
namespace BoseEinstein

open MeasureTheory
open scoped ENNReal
noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]

theorem summable_exchangeFillingMixedOccupation_positionMoment {I : Type*}
    (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
    (N : I → ℕ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (moment : I → ℝ)
    (hMoment₀ : ∀ i, 0 ≤ moment i) (hMoment : Summable (fun i ↦ p i * moment i))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (A : ExchangeMixedOccupationLabel (S := S) N → ℝ)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ z, A z ≤ moment z.1 * ‖W z.1 z.2‖ ^ 2) :
    Summable (fun z ↦ p z.1 * A z) := by
  let Z := ExchangeMixedOccupationLabel (S := S) N
  let R (z : Z) := (p z.1 * moment z.1) * ‖W z.1 z.2‖ ^ 2
  have hOcc (i : I) : HasSum (fun k ↦ ‖W i k‖ ^ 2) 1 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hW i, one_pow] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W i)
  have hRow (i : I) : HasSum (fun k ↦ R ⟨i, k⟩) (p i * moment i) := by
    simpa only [mul_one] using (hOcc i).mul_left (p i * moment i)
  have hR₀ (z : Z) : 0 ≤ R z := mul_nonneg (mul_nonneg (hp _) (hMoment₀ _)) (sq_nonneg _)
  have hR : Summable R := (summable_sigma_of_nonneg hR₀).mpr
    ⟨fun i ↦ (hRow i).summable, hMoment.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  exact hR.of_nonneg_of_le (fun z ↦ mul_nonneg (hp _) (hA₀ z)) (fun z ↦ by
    dsimp only [R]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA z) (hp _))

/-- Position moments can be summed first by selected occupation or first
by the original Gibbs label, with the same nonnegative value. -/
theorem tsum_exchangeFillingMixedArmFiber_positionMoment {I : Type*}
    (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
    (N : I → ℕ) (s : S) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (moment : I → ℝ)
    (hMoment₀ : ∀ i, 0 ≤ moment i) (hMoment : Summable (fun i ↦ p i * moment i))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (A : ExchangeMixedOccupationLabel (S := S) N → ℝ)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ z, A z ≤ moment z.1 * ‖W z.1 z.2‖ ^ 2) :
    (∑' n, ∑' z : ExchangeMixedArmFiber N s n, p z.val.1 * A z.val) =
      ∑' i, p i * ∑' k, A ⟨i, k⟩ := by
  let Z := ExchangeMixedOccupationLabel (S := S) N
  let Q (z : Z) := p z.1 * A z
  have hQ : Summable Q := summable_exchangeFillingMixedOccupation_positionMoment μ N p hp moment
    hMoment₀ hMoment W hW A hA₀ hA
  calc
    _ = ∑' z : Z, Q z := (hQ.hasSum.tsum_fiberwise (fun z : Z ↦ z.2.val s)).tsum_eq
    _ = ∑' i, ∑' k, (p i * A ⟨i, k⟩) := hQ.tsum_sigma
    _ = _ := tsum_congr (fun i ↦ tsum_mul_left)

end
end BoseEinstein

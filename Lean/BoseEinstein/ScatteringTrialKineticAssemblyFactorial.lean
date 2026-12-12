import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Pair and triple factorial density estimates

Each displacement from the first marked particle has the same Haar integral
as the kernel at the origin. For a triple there are two independent
displacements, yielding the square of the integrated gradient norm.
-/

namespace BoseEinstein

open MeasureTheory Measure
open scoped ENNReal

variable {A : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A]
variable (ν : Measure A) [IsAddLeftInvariant ν] [IsNegInvariant ν]

private theorem measurable_scatteringTrialDisplacement (x : A) :
    Measurable (fun y : A ↦ x - y) := by
  simp only [sub_eq_add_neg]
  exact measurable_const.add measurable_id.neg

/-- Integrating an ordered pair kernel against a bounded factorial
density costs one volume times the one-displacement integral. -/
theorem scatteringTrial_lintegral_pairFactorial_le
    {ρ : A → A → ℝ≥0∞} {C : ℝ≥0∞} (hρ : ∀ x y, ρ x y ≤ C)
    {K : A → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x, ∫⁻ y, ρ x y * K (x - y) ∂ν ∂ν) ≤
      ν Set.univ * C * (∫⁻ y, K y ∂ν) := by
  have hRow (x : A) : (∫⁻ y, C * K (x - y) ∂ν) = C * (∫⁻ y, K y ∂ν) := by
    have hMeas : Measurable (fun y ↦ K (x - y)) :=
      hK.comp (measurable_scatteringTrialDisplacement x)
    rw [lintegral_const_mul C hMeas,
      lintegral_sub_left_eq_self K x]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, C * K (x - y) ∂ν ∂ν :=
      lintegral_mono (fun x ↦ lintegral_mono (fun y ↦ mul_le_mul_of_nonneg_right (hρ x y) bot_le))
    _ = _ := by
      simp_rw [hRow, lintegral_const]
      ac_rfl

/-- The ordered triple cross terms cost one volume times the square
of the one-displacement gradient integral. -/
theorem scatteringTrial_lintegral_tripleFactorial_le
    {ρ : A → A → A → ℝ≥0∞} {C : ℝ≥0∞} (hρ : ∀ x y z, ρ x y z ≤ C)
    {g : A → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, ρ x y z * (g (x - y) * g (x - z)) ∂ν ∂ν ∂ν) ≤
      ν Set.univ * C * (∫⁻ y, g y ∂ν) ^ 2 := by
  have hMeas (x : A) : Measurable (fun y ↦ g (x - y)) :=
    hg.comp (measurable_scatteringTrialDisplacement x)
  have hRow (x y : A) : (∫⁻ z, C * (g (x - y) * g (x - z)) ∂ν) =
      (C * g (x - y)) * (∫⁻ z, g z ∂ν) := by
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul _ (hMeas x), lintegral_sub_left_eq_self g x]
  have hRow' (x : A) : (∫⁻ y, ∫⁻ z, C * (g (x - y) * g (x - z)) ∂ν ∂ν) =
      C * (∫⁻ z, g z ∂ν) ^ 2 := by
    simp_rw [hRow, mul_right_comm C _ (∫⁻ z, g z ∂ν)]
    rw [lintegral_const_mul _ (hMeas x), lintegral_sub_left_eq_self g x, pow_two, mul_assoc]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, C * (g (x - y) * g (x - z)) ∂ν ∂ν ∂ν :=
      lintegral_mono (fun x ↦ lintegral_mono (fun y ↦ lintegral_mono
        (fun z ↦ mul_le_mul_of_nonneg_right (hρ x y z) bot_le)))
    _ = _ := by
      simp_rw [hRow', lintegral_const]
      ac_rfl

end BoseEinstein

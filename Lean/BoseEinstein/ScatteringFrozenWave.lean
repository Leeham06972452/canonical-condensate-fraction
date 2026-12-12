import BoseEinstein.PositionPolarIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Freezing a smooth low-momentum wave at the partner

The gradient bound controls the replacement within the interaction
range. For an averaging measure with zero first moment, the Hessian
bound controls the replacement to second order in the shell radius.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

/-- Pointwise error when the low-momentum part is frozen at the origin. -/
theorem norm_frozenWave_sub_original_le_gradient {H F : Position → ℂ} {R M : ℝ}
    (hF : Differentiable ℝ F) (hR : 0 ≤ R)
    (hGrad : ∀ y ∈ closedBall (0 : Position) R, ‖fderiv ℝ F y‖ ≤ M)
    {x : Position} (hx : x ∈ closedBall (0 : Position) R) :
    ‖(H x + F 0) - (H x + F x)‖ ≤ M * ‖x‖ := by
  have h := (convex_closedBall (0 : Position) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hF y) hGrad (mem_closedBall_self hR) hx
  simpa only [add_sub_add_left_eq_sub, norm_sub_rev (F 0) (F x), sub_zero] using h

private theorem norm_firstOrderRemainder_le_hessian {F : Position → ℂ} {R M : ℝ}
    (hF : ContDiff ℝ 2 F) (hM : 0 ≤ M)
    (hHess : ∀ y ∈ closedBall (0 : Position) R, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M)
    {x : Position} (hx : x ∈ closedBall (0 : Position) R) :
    ‖F x - fderiv ℝ F 0 x - F 0‖ ≤ M * ‖x‖ ^ 2 := by
  let A := fderiv ℝ F 0
  let G (y : Position) := F y - A y
  have hD : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hDA : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hR : 0 ≤ R := by
    rw [mem_closedBall, dist_zero_right] at hx
    exact (norm_nonneg _).trans hx
  have hSub : closedBall (0 : Position) ‖x‖ ⊆ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right] at hx
    exact closedBall_subset_closedBall hx
  have hGD (y : Position) : HasFDerivAt G (fderiv ℝ F y - A) y :=
    (hD y).hasFDerivAt.sub A.hasFDerivAt
  have hBound (y : Position) (hy : y ∈ closedBall (0 : Position) ‖x‖) :
      ‖fderiv ℝ G y‖ ≤ M * ‖x‖ := by
    have h := (convex_closedBall (0 : Position) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDA z) hHess (mem_closedBall_self hR) (hSub hy)
    rw [(hGD y).fderiv]
    exact (by simpa only [A, sub_zero] using h :
      ‖fderiv ℝ F y - A‖ ≤ M * ‖y‖).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_zero_right] using hy) hM)
  have h := (convex_closedBall (0 : Position) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hGD y).differentiableAt) hBound (x := (0 : Position)) (y := x) (mem_closedBall_self (norm_nonneg x)) (by rw [mem_closedBall, dist_zero_right])
  simpa only [G, map_zero, sub_zero, pow_two, mul_assoc] using h

/-- The centered averaging measure removes the linear Taylor term. -/
theorem norm_average_sub_center_le_hessian {μ : Measure Position} [IsProbabilityMeasure μ]
    {F : Position → ℂ} {R M : ℝ} (hF : ContDiff ℝ 2 F) (hM : 0 ≤ M)
    (hHess : ∀ y ∈ closedBall (0 : Position) R, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M)
    (hSupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : Position) R)
    (hId : Integrable (fun x : Position ↦ x) μ) (hInt : Integrable F μ)
    (hCenter : (∫ x : Position, x ∂μ) = 0) :
    ‖(∫ x, F x ∂μ) - F 0‖ ≤ M * R ^ 2 := by
  let A := fderiv ℝ F 0
  have hGradInt : Integrable (fun x ↦ A x) μ := A.integrable_comp hId
  have hEq : (∫ x, F x - A x - F 0 ∂μ) = (∫ x, F x ∂μ) - F 0 := by
    have hSub := integral_sub (hInt.sub hGradInt) (integrable_const (F 0))
    simp only [Pi.sub_apply] at hSub
    rw [hSub, integral_sub hInt hGradInt,
      A.integral_comp_comm hId, hCenter, map_zero, sub_zero, integral_const, probReal_univ, one_smul]
  have hNear : ∀ᵐ x ∂μ, ‖F x - A x - F 0‖ ≤ M * R ^ 2 := by
    filter_upwards [hSupp] with x hx
    have h := norm_firstOrderRemainder_le_hessian hF hM hHess hx
    rw [mem_closedBall, dist_zero_right] at hx
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hM)
  have h := norm_integral_le_of_norm_le_const hNear
  rwa [hEq, probReal_univ, mul_one] at h

/-- An even spatial density has a vanishing first moment. -/
theorem integral_position_eq_zero_of_even_density (g : Position → ℝ≥0∞)
    (hg : ∀ x, g (-x) = g x) :
    (∫ x : Position, x ∂(volume : Measure Position).withDensity g) = 0 := by
  let μ := (volume : Measure Position).withDensity g
  have hn := Measure.measurePreserving_neg (volume : Measure Position)
  have hInv : μ.map Neg.neg = μ := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    dsimp only [μ]
    rw [
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
    simpa only [Function.comp_apply, hg] using
      hn.setLIntegral_comp_preimage_emb (measurableEmbedding_neg (α := Position)) g s
  change (∫ x : Position, x ∂μ) = 0
  have h := integral_map (μ := μ) (f := fun x : Position ↦ x)
    measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  rw [hInv, integral_neg] at h
  have hTwo : (2 : ℝ) • (∫ x : Position, x ∂μ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

end
end BoseEinstein

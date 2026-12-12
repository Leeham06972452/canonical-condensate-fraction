import BoseEinstein.SparseFieldTiltedStationarity

/-! # Sign conventions for the physical static-field cut -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

theorem staticFieldEndpointKernel_neg_neg (b : Box) (v : Interaction) (l a : ℝ)
    (f : Torus b.side → ℝ) :
    staticFieldEndpointKernel b v l (fun x ↦ -f x) (-a) = staticFieldEndpointKernel b v l f a := by
  unfold staticFieldEndpointKernel
  funext ω
  simp only [staticFieldHalfWeight, staticFieldHalfOccupation, Finset.sum_neg_distrib, integral_neg, neg_mul_neg]

theorem wholePeriodInteractingFieldKernel_neg_eq_attractive (b : Box) (v : Interaction) (l : ℝ)
    (f : Torus b.side → ℝ) :
    wholePeriodInteractingFieldKernel b v l (fun x ↦ -f x) = staticFieldEndpointKernel b v l f l :=
  staticFieldEndpointKernel_neg_neg b v l l f

theorem canonicalStaticFieldLoopMeasure_neg_eq_attractive (b : Box) (v : Interaction)
    (T : Temperature) (f : Torus b.side → ℝ) :
    canonicalStaticFieldLoopMeasure b v T (fun x ↦ -f x) (-1) = canonicalStaticFieldLoopMeasure b v T f 1 := by
  simpa only [neg_one_mul] using canonicalStaticFieldLoopMeasure_scale b v T f 1

/-- The attractive cut density is exactly the signed-potential density
used in the centered physical subperiod formula. -/
theorem canonicalStaticFieldCutOneBodyDensity_neg_eq_attractive (b : Box) (v : Interaction)
    (T : Temperature) (f : Torus b.side → ℝ) :
    canonicalStaticFieldCutOneBodyDensity b v T (fun x ↦ -f x) (-1) =
      canonicalStaticFieldCutOneBodyDensity b v T f 1 := by
  have h : (-1 : ℝ) / T.val / 2 = -(1 / T.val / 2) := by rw [neg_div, neg_div]
  funext x
  unfold canonicalStaticFieldCutOneBodyDensity canonicalStaticFieldCutConfigurationDensity
  apply Finset.sum_congr rfl
  intro root _
  apply lintegral_congr
  intro U
  apply lintegral_congr
  intro Y
  unfold canonicalStaticFieldEndpointDensity
  simp only [canonicalStaticFieldLoopMeasure_neg_eq_attractive, h, staticFieldEndpointKernel_neg_neg]

end
end BoseEinstein

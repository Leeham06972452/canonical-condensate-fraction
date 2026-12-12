import BoseEinstein.ProductDensities

/-!
# The finite Gibbs law of retained mark positions

The reference law at retained pairs is a product of individual endpoint
laws. The exclusion among their endpoints is a restriction of this
product and contributes a single hard-core indicator to its density.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal BigOperators

variable {J X : Type*} [Fintype J] [MeasurableSpace X]

/-- Restricting the product of the one-pair endpoint laws multiplies
the product density by the indicator of simultaneous pair separation. -/
theorem openArm_restrictProduct_withDensity (μ : J → Measure X) [∀ j, SigmaFinite (μ j)]
    (h : J → X → ℝ≥0∞) (hh : ∀ j, Measurable (h j))
    [∀ j, SigmaFinite ((μ j).withDensity (h j))]
    (allowed : Set (J → X)) (hAllowed : MeasurableSet allowed) :
    (Measure.pi (fun j ↦ (μ j).withDensity (h j))).restrict allowed =
      (Measure.pi μ).withDensity (allowed.indicator (fun u ↦ ∏ j, h j (u j))) := by
  rw [prodMeasure_withDensity_eq μ h hh]
  ext A hA
  rw [Measure.restrict_apply hA, withDensity_apply _ (hA.inter hAllowed),
    withDensity_apply _ hA, lintegral_indicator hAllowed, Measure.restrict_restrict hAllowed]
  rw [Set.inter_comm A allowed]

/-- When the other coordinates are fixed, each neighboring pair
excludes a set of endpoint mass at most `ε`. The allowed mass is at
least one minus the sum of the excluded masses. -/
theorem openArm_singleSiteMass_ge (μ : Measure X) [IsProbabilityMeasure μ]
    (excluded : J → Set X) (ε : ℝ≥0∞) (hExcluded : ∀ j, μ (excluded j) ≤ ε) :
    1 - (Fintype.card J : ℝ≥0∞) * ε ≤ μ {x | ∀ j, x ∉ excluded j} := by
  let bad : Set X := ⋃ j, excluded j
  have hSet : {x | ∀ j, x ∉ excluded j} = badᶜ := by
    ext x
    simp [bad]
  rw [hSet]
  have hBad : μ bad ≤ (Fintype.card J : ℝ≥0∞) * ε := calc
    _ ≤ ∑' j, μ (excluded j) := measure_iUnion_le _
    _ ≤ ∑' _ : J, ε := ENNReal.tsum_le_tsum hExcluded
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (tsub_le_iff_right).mpr
  calc
    _ = μ Set.univ := measure_univ.symm
    _ = μ (badᶜ ∪ bad) := by rw [Set.compl_union_self]
    _ ≤ μ badᶜ + μ bad := measure_union_le _ _
    _ ≤ _ := add_le_add_right hBad _

end BoseEinstein

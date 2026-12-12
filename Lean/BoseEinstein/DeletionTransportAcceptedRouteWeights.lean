import BoseEinstein.DeletionTransportSampledLabelOverlap
import BoseEinstein.DeletionTransportTerminalMixtureComparison
import BoseEinstein.GoodSiteRouteAcceptedMixture

/-! # Averaging the pathwise comparison under the actual accepted draws -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- A positive assignment under independent site draws selects a label
from the support of the site's PMF at each site. -/
theorem deletionLabelAssignmentMass_pos_support {J A : Type*} [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A] (draw : J → PMF A) (a : J → A)
    (h : 0 < deletionLabelAssignmentMass (fun j ↦ (draw j).toMeasure) a) (j : J) :
    a j ∈ (draw j).support := by
  by_contra ha
  have hz : (draw j).toMeasure {a j} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact not_ne_iff.mp (fun hm ↦ ha (((draw j).mem_support_iff (a j)).mpr hm))
  unfold deletionLabelAssignmentMass Measure.real at h
  rw [Measure.pi_singleton, Finset.prod_eq_zero (Finset.mem_univ j) hz, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

/-- Each route is sampled from the accepted refinement law. Conditional
on that route, its physical labels are sampled independently at the visited
sites. Common draws preserve the uniform pathwise comparison, and
assignments of zero probability need no comparison. -/
theorem deletionAcceptedRouteDraw_totalVariation_le
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y) (hLevel : level ≤ depth)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    {A X : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace X]
    (draw : GoodRoutePath Good x y level → Child (base ^ level) → PMF A)
    (T₁ T₂ : GoodRoutePath Good x y level → (Child (base ^ level) → A) → SignedMeasure X)
    (δ : ℝ≥0∞) :
    let mass := acceptedRouteMass hb hAccept hChild level
    let w (p : GoodRoutePath Good x y level) (a : Child (base ^ level) → A) :=
      mass p * deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a
    (∀ p a, 0 < w p a → (T₁ p a - T₂ p a).totalVariation Set.univ ≤ δ) →
    ((∑ p, ∑ a, w p a • T₁ p a) - ∑ p, ∑ a, w p a • T₂ p a).totalVariation Set.univ ≤ δ := by
  intro mass w hTV
  let D := GoodRoutePath Good x y level × (Child (base ^ level) → A)
  let weight (d : D) := w d.1 d.2
  let S₁ (d : D) := T₁ d.1 d.2
  let S₂ (d : D) := if 0 < weight d then T₂ d.1 d.2 else S₁ d
  have hNonneg (d : D) : 0 ≤ weight d :=
    mul_nonneg (acceptedRouteMass_nonneg hb hAccept hChild level d.1) (deletionLabelAssignmentMass_nonneg _ _)
  have hSum : ∑ d : D, weight d = 1 := by
    rw [Fintype.sum_prod_type]
    change ∑ p, ∑ a, mass p * deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a = 1
    simp only [← Finset.mul_sum, sum_deletionLabelAssignmentMass, mul_one]
    exact sum_acceptedRouteMass hb hAccept hChild level hLevel
  have hPaired (d : D) : (S₁ d - S₂ d).totalVariation Set.univ ≤ δ := by
    by_cases h : 0 < weight d
    · simpa only [S₁, S₂, ite_eq_left h] using hTV d.1 d.2 h
    · simp [S₂, h, SignedMeasure.totalVariation_zero]
  have hSecond : ∑ d : D, weight d • S₂ d = ∑ d : D, weight d • T₂ d.1 d.2 := by
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : 0 < weight d
    · simp [S₂, h]
    · simp [show weight d = 0 from le_antisymm (le_of_not_gt h) (hNonneg d)]
  have hBound := deletionWeightedMixture_totalVariation_le Finset.univ weight S₁ S₂ δ
    (fun d _ ↦ hNonneg d) hSum.le (fun d _ ↦ hPaired d)
  rw [hSecond, Fintype.sum_prod_type, Fintype.sum_prod_type] at hBound
  exact hBound

end
end BoseEinstein

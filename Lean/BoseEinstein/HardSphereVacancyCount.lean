import BoseEinstein.SingletonDeletion
import BoseEinstein.HardSphereVacancyInsertion

/-!
# Canonical weight of a marked occupied vacancy site

The per-permutation separation identity sums over the possible marked
labels. The sum cancels the factorial ratio of the neighboring sectors.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The indicator of a marked isolated singleton at one site. -/
def occupiedSiteInsertionTest (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : Torus b.side) :
    CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞ :=
  (vacantSiteEvent (b.withParticles m) t (2 * a.val) z ×ˢ confinedSingletonEvent b t (a.val / 4) z).indicator 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The adjacent-sector mass identity with a measurable test on the
vacant bath after deletion. -/
theorem hardSphere_vacantSite_mass_identity_on (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (m : ℕ) (z : Torus b.side)
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {H : Set (CanonicalLoopSample (b.withParticles m))} (hH : MeasurableSet H)
    (hHU : H ⊆ vacantSiteEvent (b.withParticles m) (T.val⁻¹ / 2) (2 * a.val) z) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    let W := freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) z)
    ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T) *
      (∫⁻ p, singletonDeletionSum b m ((H ×ˢ confinedSingletonEvent b t (a.val / 4) z).indicator 1) p
        ∂canonicalLoopMeasure B (.hardSphere a) T) =
    ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T) *
      (W * canonicalLoopMeasure A (.hardSphere a) T H) := by
  intro A B t W
  let U := H
  let V := confinedSingletonEvent b t (a.val / 4) z
  let Φ := (U ×ˢ V).indicator (1 : CanonicalLoopSample A × LoopPathSample (b.withParticles 1) → ℝ≥0∞)
  let G := U.indicator (fun _ ↦ W)
  have hU : MeasurableSet U := hH
  have hV : MeasurableSet V := measurableSet_confinedSingletonEvent b t (a.val / 4) z
  have hΦ : Measurable Φ := measurable_const.indicator (hU.prod hV)
  have hG : Measurable G := measurable_const.indicator hU
  have hFixed (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
      (∫⁻ p, Φ (singletonDeletionMark b m i τ p)
        ∂fixedPermutationLoopMeasure B (.hardSphere a) t (adjoinSingletonPermutation i τ)) =
      ∫⁻ p, G (τ, p) ∂fixedPermutationLoopMeasure A (.hardSphere a) t τ := by
    let E := splitLoopPathSample B (singletonLabelSplit i)
    let S := (fun p : LoopPathSample A ↦ (τ, p)) ⁻¹' U
    let P := E ⁻¹' (S ×ˢ V)
    have hS : MeasurableSet S := (measurable_const.prodMk measurable_id) hU
    have hP : MeasurableSet P := E.measurable (hS.prod hV)
    have hf : (fun p ↦ Φ (singletonDeletionMark b m i τ p)) =
        P.indicator (fun _ : LoopPathSample B ↦ (1 : ℝ≥0∞)) := by
      funext p
      have he : singletonDeletionMark b m i τ p ∈ U ×ˢ V ↔ p ∈ P := Iff.rfl
      change (U ×ˢ V).indicator 1 (singletonDeletionMark b m i τ p) = _
      by_cases hp : p ∈ P
      · rw [Set.indicator_of_mem (he.mpr hp), Set.indicator_of_mem hp, Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h ↦ hp (he.mp h)), Set.indicator_of_notMem hp]
    have hg : (fun p : LoopPathSample A ↦ G (τ, p)) = S.indicator (fun _ ↦ W) := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        exact Set.indicator_of_mem (show (τ, p) ∈ U from hp) _
      · rw [Set.indicator_of_notMem hp]
        exact Set.indicator_of_notMem (show (τ, p) ∉ U from hp) _
    rw [hf, hg, lintegral_indicator hP, lintegral_indicator hS, lintegral_const, lintegral_const,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul]
    exact (hardSphere_vacancy_fixedPermutation_mass_on b a t m z i τ hH hHU).trans (mul_comm _ _)
  have hEq := singletonDeletion_expectation_of_fixedPermutation b (.hardSphere a) T m hZ₁ hZ₂ hΦ hG hFixed
  change ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T) *
      (∫⁻ p, singletonDeletionSum b m Φ p ∂canonicalLoopMeasure B (.hardSphere a) T) = _
  rw [hEq]
  dsimp only [G]
  rw [lintegral_indicator hU, lintegral_const, Measure.restrict_apply_univ]

/-- The adjacent-sector mass identity for one vacancy site. The deletion
sum counts isolated singleton marks in the larger sector. -/
theorem hardSphere_vacantSite_mass_identity (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (m : ℕ) (z : Torus b.side)
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    let W := freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) z)
    ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T) *
      (∫⁻ p, singletonDeletionSum b m (occupiedSiteInsertionTest b a t m z) p
        ∂canonicalLoopMeasure B (.hardSphere a) T) =
    ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T) *
      (W * canonicalLoopMeasure A (.hardSphere a) T (vacantSiteEvent A t (2 * a.val) z)) :=
  hardSphere_vacantSite_mass_identity_on b a T m z hZ₁ hZ₂
    (measurableSet_vacantSiteEvent (b.withParticles m) (T.val⁻¹ / 2) (2 * a.val) z) subset_rfl

end
end BoseEinstein

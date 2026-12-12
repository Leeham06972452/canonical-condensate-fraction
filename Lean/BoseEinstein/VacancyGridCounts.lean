import BoseEinstein.HardSphereVacancyCount
import BoseEinstein.ConfinedSingletonTranslation

/-!
# Vacancy and isolated singleton counts on a finite grid
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The number of centers whose closed exclusion ball is avoided by all paths. -/
def vacantSiteCount {I : Type*} [Fintype I] (b : Box) (t R : ℝ) (z : I → Torus b.side)
    (p : CanonicalLoopSample b) : ℝ≥0∞ :=
  ∑ i, (vacantSiteEvent b t R (z i)).indicator 1 p

/-- The number of marked isolated singleton paths confined at grid centers. -/
def occupiedVacancyCount {I : Type*} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (p : CanonicalLoopSample (b.withParticles (m + 1))) : ℝ≥0∞ :=
  ∑ i, singletonDeletionSum b m (occupiedSiteInsertionTest b a t m (z i)) p

private theorem measurable_occupiedSiteInsertionTest (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (m : ℕ) (z : Torus b.side) :
    Measurable (occupiedSiteInsertionTest b a t m z) :=
  measurable_const.indicator
    ((measurableSet_vacantSiteEvent (b.withParticles m) t (2 * a.val) z).prod
      (measurableSet_confinedSingletonEvent b t (a.val / 4) z))

set_option maxHeartbeats 650000 in
/-- The total canonical occupied-site mass equals the vacancy mass in
the smaller sector times the common singleton weight. -/
theorem hardSphere_vacancyGrid_mass_identity {I : Type*} [Fintype I] (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    let W := freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) 0)
    ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T) *
      (∫⁻ p, occupiedVacancyCount b a t m z p ∂canonicalLoopMeasure B (.hardSphere a) T) =
    ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T) *
      (W * ∫⁻ p, vacantSiteCount A t (2 * a.val) z p ∂canonicalLoopMeasure A (.hardSphere a) T) := by
  intro A B t W
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let ν := canonicalLoopMeasure B (.hardSphere a) T
  let Z₁ := ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)
  let Z₂ := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let U (i : I) := vacantSiteEvent A t (2 * a.val) (z i)
  let J (i : I) := singletonDeletionSum b m (occupiedSiteInsertionTest b a t m (z i))
  calc
    _ = ∑ i, Z₂ * ∫⁻ p, J i p ∂ν := by
      change Z₂ * (∫⁻ p, ∑ i, J i p ∂ν) = _
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_singletonDeletionSum b m
        (measurable_occupiedSiteInsertionTest b a t m (z i))), Finset.mul_sum]
    _ = ∑ i, Z₁ * (W * μ (U i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := hardSphere_vacantSite_mass_identity b a T m (z i) hZ₁ hZ₂
      dsimp only at h
      rw [freeSingletonLoopMeasure_confined_eq_zero_center b t (a.val / 4) (z i)] at h
      exact h
    _ = _ := by
      change (∑ i, Z₁ * (W * μ (U i))) = Z₁ * (W * ∫⁻ p, ∑ i, (U i).indicator 1 p ∂μ)
      have hMeas (i : I) : Measurable ((U i).indicator (1 : CanonicalLoopSample A → ℝ≥0∞)) :=
        measurable_const.indicator (measurableSet_vacantSiteEvent A t (2 * a.val) (z i))
      rw [lintegral_finsetSum _ (fun i _ ↦ hMeas i), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hUi : MeasurableSet (U i) := measurableSet_vacantSiteEvent A t (2 * a.val) (z i)
      rw [lintegral_indicator hUi]
      change Z₁ * (W * μ (U i)) = Z₁ * (W * ∫⁻ _p, 1 ∂μ.restrict (U i))
      rw [lintegral_const, one_mul, Measure.restrict_apply_univ]

private theorem confinedSingletonEvent_disjoint {b : Box} (t : ℝ) {r : ℝ}
    {x y : Torus b.side} (hxy : 2 * r ≤ torusDistance b.side x y) :
    Disjoint (confinedSingletonEvent b t r x) (confinedSingletonEvent b t r y) := by
  rw [Set.disjoint_left]
  intro p hx hy
  let w := (singletonInsertedBranches b t p).1 (0 : Time) (0 : Fin 1)
  have hxw : torusDistance b.side w x < r := hx.1 (mem_range_self 0) 0
  have hyw : torusDistance b.side w y < r := hy.1 (mem_range_self 0) 0
  have h := torusDistance_triangle b.side x w y
  rw [torusDistance_comm b.side x w] at h
  linarith

set_option maxHeartbeats 650000 in
/-- Each marked singleton can be counted at most once in a separated grid. -/
theorem occupiedVacancyCount_le_particles {I : Type*} [Fintype I] (b : Box)
    (a : {a : ℝ // 0 < a}) (t : ℝ) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ i j : I, i ≠ j → 2 * (a.val / 4) ≤ torusDistance b.side (z i) (z j))
    (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    occupiedVacancyCount b a t m z p ≤ (m + 1 : ℕ) := by
  classical
  let Φ (i : I) := occupiedSiteInsertionTest b a t m (z i)
  let test (i : I) (j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :=
    if p.1 = adjoinSingletonPermutation j τ then Φ i (singletonDeletionMark b m j τ p.2) else 0
  have hSite (q : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1)) :
      (∑ i, Φ i q) ≤ 1 := by
    let S (i : I) := vacantSiteEvent (b.withParticles m) t (2 * a.val) (z i) ×ˢ
      confinedSingletonEvent b t (a.val / 4) (z i)
    change (∑ i, (S i).indicator 1 q) ≤ 1
    by_cases h : ∃ i, q ∈ S i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi, Pi.one_apply]
      · intro j _ hji
        have hj : q ∉ S j := fun hq ↦
          Set.disjoint_left.mp (confinedSingletonEvent_disjoint t (hSep j i hji)) hq.2 hi.2
        rw [Set.indicator_of_notMem hj]
      · simp
    · have hNot (i : I) : q ∉ S i := fun hi ↦ h ⟨i, hi⟩
      simp only [Set.indicator_of_notMem (hNot _), Finset.sum_const_zero, zero_le]
  have hMark (j : Fin (m + 1)) : (∑ τ : Equiv.Perm (Fin m), ∑ i, test i j τ) ≤ 1 := by
    by_cases h : ∃ τ : Equiv.Perm (Fin m), p.1 = adjoinSingletonPermutation j τ
    · obtain ⟨τ, hτ⟩ := h
      rw [Finset.sum_eq_single τ]
      · simpa only [test, ite_eq_left hτ] using hSite (singletonDeletionMark b m j τ p.2)
      · intro υ _ hυ
        have hh : p.1 ≠ adjoinSingletonPermutation j υ := fun he ↦
          hυ (adjoinSingletonPermutation_injective j (he.symm.trans hτ))
        simp only [test, ite_eq_right hh, Finset.sum_const_zero]
      · simp
    · have hh (τ : Equiv.Perm (Fin m)) : p.1 ≠ adjoinSingletonPermutation j τ := fun hτ ↦ h ⟨τ, hτ⟩
      simp only [test, ite_eq_right (hh _), Finset.sum_const_zero, zero_le]
  calc
    _ = ∑ j, ∑ τ, ∑ i, test i j τ := by
      change (∑ i, ∑ j, ∑ τ, test i j τ) = _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_comm)
    _ ≤ ∑ _j : Fin (m + 1), (1 : ℝ≥0∞) := Finset.sum_le_sum (fun j _ ↦ hMark j)
    _ = _ := by simp

end
end BoseEinstein

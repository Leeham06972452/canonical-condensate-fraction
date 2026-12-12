import BoseEinstein.VacancyCountStep

/-!
# Summing masses of finite vacancy-count classes
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The two integer counts on a grid in one loop sample. -/
def vacancySiteCounts {I : Type*} [Fintype I] (b : Box) (a t : ℝ)
    (z : I → Torus b.side) (p : CanonicalLoopSample b) : ℕ × ℕ :=
  ((vacantSites b t (2 * a) z p).card, (occupiedVacancySites b a t z p).card)

theorem vacancyCountEvent_eq_fiber {I : Type*} [Fintype I] (b : Box) (a t : ℝ)
    (z : I → Torus b.side) (q : ℕ × ℕ) :
    vacancyCountEvent b a t z q.1 q.2 = vacancySiteCounts b a t z ⁻¹' {q} := by
  rcases q with ⟨u, j⟩
  ext p
  simp [vacancyCountEvent, vacancySiteCounts]

set_option maxHeartbeats 1150000 in
theorem sum_vacancyCountMass_toReal {I : Type*} [Fintype I] (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (z : I → Torus b.side) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (S : Finset (ℕ × ℕ)) :
    (∑ q ∈ S, (vacancyCountMass b a T z q.1 q.2).toReal) =
      interactionPartitionFunction b (.hardSphere a) T *
        (canonicalLoopMeasure b (.hardSphere a) T).real (vacancySiteCounts b a.val (T.val⁻¹ / 2) z ⁻¹' ↑S) := by
  let μ := canonicalLoopMeasure b (.hardSphere a) T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let t := T.val⁻¹ / 2
  let F := vacancySiteCounts b a.val t z
  let E (q : ℕ × ℕ) := vacancyCountEvent b a.val t z q.1 q.2
  have hE (q : ℕ × ℕ) : E q = F ⁻¹' {q} := vacancyCountEvent_eq_fiber b a.val t z q
  have hD : PairwiseDisjoint (↑S) E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [hE i, hE j]
    apply Set.disjoint_left.mpr
    intro p hp hq
    change F p = i at hp
    change F p = j at hq
    exact hij (hp.symm.trans hq)
  have hUnion : F ⁻¹' (↑S : Set (ℕ × ℕ)) = ⋃ q ∈ S, E q := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion₂.mpr ⟨F p, hp, by simp only [hE, mem_preimage, mem_singleton_iff]⟩
    · intro hp
      obtain ⟨q, hq, hP⟩ := mem_iUnion₂.mp hp
      rw [hE] at hP
      change F p = q at hP
      change F p ∈ S
      rwa [hP]
  have hSum : μ.real (F ⁻¹' ↑S) = ∑ q ∈ S, μ.real (E q) := by
    rw [hUnion]
    exact measureReal_biUnion_finset hD (fun q _ ↦ measurableSet_vacancyCountEvent b a t z q.1 q.2)
  have hM (q : ℕ × ℕ) : (vacancyCountMass b a T z q.1 q.2).toReal = Z * μ.real (E q) := by
    change (ENNReal.ofReal Z * μ (E q)).toReal = _
    have hZ₀ : 0 ≤ Z := hZ.le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ₀, Measure.real_def]
  change (∑ q ∈ S, (vacancyCountMass b a T z q.1 q.2).toReal) = Z * μ.real (F ⁻¹' ↑S)
  simp only [hM, hSum, Finset.mul_sum]

theorem sum_vacancyCountMass_toReal_le_partitionFunction {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (z : I → Torus b.side)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) (S : Finset (ℕ × ℕ)) :
    (∑ q ∈ S, (vacancyCountMass b a T z q.1 q.2).toReal) ≤ interactionPartitionFunction b (.hardSphere a) T := by
  let μ := canonicalLoopMeasure b (.hardSphere a) T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  rw [sum_vacancyCountMass_toReal b a T z hZ S]
  have h := measureReal_mono (μ := μ) (subset_univ (vacancySiteCounts b a.val (T.val⁻¹ / 2) z ⁻¹' ↑S))
  simpa only [probReal_univ, mul_one] using mul_le_mul_of_nonneg_left h hZ.le

end
end BoseEinstein

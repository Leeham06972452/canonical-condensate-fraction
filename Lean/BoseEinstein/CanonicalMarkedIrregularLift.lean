import BoseEinstein.CanonicalVacancyHalves
import BoseEinstein.HalfPeriodIncrements
import BoseEinstein.HardSphereVacancyInsertion
import BoseEinstein.MarkedSegmentCanonicalDomination
import BoseEinstein.SingletonMeshOscillation
import OAI.Analysis.HardSphere.Cutoffs.PathLift

/-! # Actual canonical lifts and the two-cell modulus comparison -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff

open private canonicalLoopBranch from BoseEinstein.CanonicalVacancyHalves

noncomputable section

/-- The actual continuous Euclidean lift of a labelled canonical half path,
with its initial representative chosen in the torus fundamental interval. -/
def canonicalLoopHalfLift (b : Box) (T : Temperature) (j : Bool) (p : CanonicalLoopSample b)
    (i : Fin b.particles) : EuclideanPath :=
  let s := branchToBridgeSample b (canonicalLoopBranch b j p)
  fun d ↦ ContinuousMap.const Time ((AddCircle.equivIco b.side.val 0 (s.2 i d)).val) +
    liftedHalfIncrements b (T.val⁻¹ / 2) s i d

theorem isPathLift_canonicalLoopHalfLift (b : Box) (T : Temperature) (j : Bool) (p : CanonicalLoopSample b)
    (i : Fin b.particles) :
    IsPathLift (MarkedSegment.singleSegment (canonicalLoopHalfPath b T j p) i) (canonicalLoopHalfLift b T j p i) := by
  intro d u
  let s := branchToBridgeSample b (canonicalLoopBranch b j p)
  change ((canonicalLoopHalfLift b T j p i d u : ℝ) : AddCircle b.side.val) =
    bridgeTrajectory b (T.val⁻¹ / 2) s u i d
  rw [liftedHalfIncrements_project]
  simp only [canonicalLoopHalfLift, ContinuousMap.add_apply, ContinuousMap.const_apply, AddCircle.coe_add,
    AddCircle.coe_equivIco, s]

private def oscillationMeshIndex {m : ℕ} (hm : 0 < m) (u : Time) : Fin m :=
  ⟨min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m - 1), (min_le_right _ _).trans_lt (Nat.sub_lt hm Nat.one_pos)⟩

private theorem exists_meshTime_of_binBounds {m : ℕ} (i : Fin m) (u : Time)
    (hl : (i : ℝ) ≤ (m : ℝ) * (u : ℝ)) (hr : (m : ℝ) * (u : ℝ) ≤ (i : ℝ) + 1) :
    ∃ x : Time, meshTime i x = u := by
  let x : Time := ⟨(m : ℝ) * (u : ℝ) - (i : ℝ), by constructor <;> linarith⟩
  refine ⟨x, Subtype.ext ?_⟩
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  change ((i : ℝ) + ((m : ℝ) * (u : ℝ) - (i : ℝ))) / (m : ℝ) = (u : ℝ)
  field_simp
  ring

private theorem exists_meshTime_oscillationIndex {m : ℕ} (hm : 0 < m) (u : Time) :
    ∃ x : Time, meshTime (oscillationMeshIndex hm u) x = u := by
  have hNonneg : 0 ≤ (m : ℝ) * (u : ℝ) := mul_nonneg (Nat.cast_nonneg _) u.property.1
  apply exists_meshTime_of_binBounds
  · refine le_trans ?_ (Nat.floor_le hNonneg)
    exact_mod_cast min_le_left ⌊(m : ℝ) * (u : ℝ)⌋₊ (m - 1)
  · by_cases h : ⌊(m : ℝ) * (u : ℝ)⌋₊ ≤ m - 1
    · exact (Nat.lt_floor_add_one _).le.trans_eq (by simp [oscillationMeshIndex, min_eq_left h])
    · have hEq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      simpa only [oscillationMeshIndex, Fin.val_mk, min_eq_right (le_of_not_ge h), hEq] using
        mul_le_of_le_one_right (Nat.cast_nonneg m : (0 : ℝ) ≤ m) u.property.2

private theorem oscillationMeshIndex_neighbor {m : ℕ} (hm : 0 < m) {u v : Time}
    (huv : (u : ℝ) ≤ v) (hgap : (v : ℝ) - (u : ℝ) ≤ 1 / (m : ℝ)) :
    (oscillationMeshIndex hm u).val ≤ (oscillationMeshIndex hm v).val ∧
      (oscillationMeshIndex hm v).val ≤ (oscillationMeshIndex hm u).val + 1 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv : 0 ≤ (m : ℝ) * (v : ℝ) := mul_nonneg hm'.le v.property.1
  have hFloor : ⌊(m : ℝ) * (u : ℝ)⌋₊ ≤ ⌊(m : ℝ) * (v : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left huv hm'.le)
  have hFloor' : ⌊(m : ℝ) * (v : ℝ)⌋₊ ≤ ⌊(m : ℝ) * (u : ℝ)⌋₊ + 1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt hv]
    push_cast
    have hDiff := (le_div_iff₀ hm').mp hgap
    linarith only [Nat.lt_floor_add_one ((m : ℝ) * (u : ℝ)), hDiff]
  exact ⟨min_le_min hFloor le_rfl, by dsimp [oscillationMeshIndex]; omega⟩

private theorem projected_distance_meshTime_le {L : SideLength} {m : ℕ} {δ : ℝ}
    {ω : ConfigurationPath 1 L} (h : ω ∉ singletonMeshOscillation L m δ) (i : Fin m) (u v : Time) :
    torusDistance L (ω (meshTime i u) 0) (ω (meshTime i v) 0) ≤ δ := by
  have hLocal : intervalDiameter 0 1 (meshSegment i ω) ≤ δ := le_of_not_gt (fun hδ ↦ h ⟨i, hδ⟩)
  have hu : intervalTime 0 1 u = u := by apply Subtype.ext; simp [intervalTime]
  have hv : intervalTime 0 1 v = v := by apply Subtype.ext; simp [intervalTime]
  have hDist := intervalDistance_le 0 1 u v (meshSegment i ω)
  rw [hu, hv] at hDist
  exact hDist.trans hLocal

/-- A normalized time interval of length at most one mesh width crosses
at most two bins, so its projected oscillation is at most twice the mesh cutoff. -/
theorem projected_distance_le_of_not_mem_singletonMeshOscillation {L : SideLength} {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 ≤ δ) {ω : ConfigurationPath 1 L} (hω : ω ∉ singletonMeshOscillation L m δ)
    {u v : Time} (hgap : |(u : ℝ) - (v : ℝ)| ≤ 1 / (m : ℝ)) :
    torusDistance L (ω u 0) (ω v 0) ≤ 2 * δ := by
  wlog huv : (u : ℝ) ≤ v generalizing u v
  · rw [torusDistance_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge huv)
  have hn := oscillationMeshIndex_neighbor hm huv (by linarith only [(abs_le.mp hgap).1])
  let i := oscillationMeshIndex hm u
  let j := oscillationMeshIndex hm v
  obtain ⟨x, hx⟩ := exists_meshTime_oscillationIndex hm u
  obtain ⟨y, hy⟩ := exists_meshTime_oscillationIndex hm v
  change meshTime i x = u at hx
  change meshTime j y = v at hy
  change i.val ≤ j.val ∧ j.val ≤ i.val + 1 at hn
  by_cases hij : i = j
  · rw [← hx, ← hy, ← hij]
    exact (projected_distance_meshTime_le hω i x y).trans (by linarith)
  · have hNext : j.val = i.val + 1 := by
      have hNe : i.val ≠ j.val := fun he ↦ hij (Fin.ext he)
      omega
    have hBridge : meshTime i 1 = meshTime j 0 := by
      apply Subtype.ext
      change ((i : ℝ) + 1) / (m : ℝ) = ((j : ℝ) + 0) / (m : ℝ)
      rw [add_zero, hNext, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ torusDistance L (ω u 0) (ω (meshTime i 1) 0) +
          torusDistance L (ω (meshTime i 1) 0) (ω v 0) := torusDistance_triangle _ _ _ _
      _ ≤ δ + δ := by
        apply add_le_add
        · rw [← hx]
          exact projected_distance_meshTime_le hω i x 1
        · rw [hBridge, ← hy]
          exact projected_distance_meshTime_le hω j 0 y
      _ = _ := by ring

private theorem intervalTime_abs_sub_le (a b s q : Time) :
    |(intervalTime a b s : ℝ) - (intervalTime a b q : ℝ)| ≤ |(a : ℝ) - (b : ℝ)| := by
  have h : |(s : ℝ) - (q : ℝ)| ≤ 1 := abs_le.mpr
    ⟨by linarith [s.property.1, q.property.2], by linarith [s.property.2, q.property.1]⟩
  have he : (intervalTime a b s : ℝ) - (intervalTime a b q : ℝ) = ((s : ℝ) - (q : ℝ)) * ((b : ℝ) - (a : ℝ)) := by
    dsimp [intervalTime]
    ring
  rw [he, abs_mul, abs_sub_comm (b : ℝ) a]
  exact mul_le_of_le_one_left (abs_nonneg _) h

/-- If the projected mesh is regular, the lift is regular on all short
windows. The interval lifting lemma uses continuity to exclude excursions
through the antipodal point, including when the coordinate crosses a seam. -/
theorem liftedDiameter_le_of_not_mem_singletonMeshOscillation {L : SideLength} {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hSmall : 2 * δ < L.val / 2)
    {ω : ConfigurationPath 1 L} {ζ : EuclideanPath} (hζ : IsPathLift ω ζ)
    (hω : ω ∉ singletonMeshOscillation L m δ) (a b : Time)
    (hgap : |(a : ℝ) - (b : ℝ)| ≤ 1 / (m : ℝ)) : liftedDiameter a b ζ ≤ 2 * δ := by
  apply (interval_small_iff_lifted_small hζ a b hSmall).mp
  apply intervalDiameter_le a b ω (by positivity)
  intro s q
  exact projected_distance_le_of_not_mem_singletonMeshOscillation hm hδ hω
    ((intervalTime_abs_sub_le a b s q).trans hgap)

end
end BoseEinstein

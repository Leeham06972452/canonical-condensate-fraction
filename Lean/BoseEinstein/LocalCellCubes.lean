import BoseEinstein.LocalCubeMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Half-open cells of a Euclidean grid
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- The half-open cell used for assigning every particle to at most one cube. -/
def localHalfOpenCube (o : Fin 3 → ℝ) (l : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j ↦ Ico (o j) (o j + l))

theorem measurableSet_localHalfOpenCube (o : Fin 3 → ℝ) (l : ℝ) :
    MeasurableSet (localHalfOpenCube o l) := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

theorem localHalfOpenCube_subset_closedCube (o : Fin 3 → ℝ) (l : ℝ) :
    localHalfOpenCube o l ⊆ localClosedCube o l := by
  intro x hx j hj
  exact Ico_subset_Icc_self (hx j hj)

theorem restrict_localHalfOpenCube_eq (o : Fin 3 → ℝ) (l : ℝ) :
    (volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube o l) =
      volume.restrict (localClosedCube o l) := by
  change (Measure.pi (fun _ ↦ (volume : Measure ℝ))).restrict (localHalfOpenCube o l) =
    (Measure.pi (fun _ ↦ (volume : Measure ℝ))).restrict (localClosedCube o l)
  rw [localHalfOpenCube, localClosedCube, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  simp only [restrict_Ico_eq_restrict_Icc]

/-- The lower corner of the grid cell at a lattice index. -/
def localGridOrigin (base : Fin 3 → ℝ) (l : ℝ) (k : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun j ↦ base j + l * (k j : ℝ)

theorem pairwise_disjoint_localGridCells (base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    Pairwise (fun k m : Fin 3 → ℤ ↦
      Disjoint (localHalfOpenCube (localGridOrigin base l k) l)
        (localHalfOpenCube (localGridOrigin base l m) l)) := by
  intro k m hkm
  obtain ⟨j, h⟩ : ∃ j, k j ≠ m j := by
    by_contra! h
    exact hkm (funext h)
  apply Set.disjoint_left.2
  intro x hk hm
  have hk' : x j ∈ Ico (base j + l * (k j : ℝ)) (base j + l * (k j : ℝ) + l) := hk j (mem_univ j)
  have hm' : x j ∈ Ico (base j + l * (m j : ℝ)) (base j + l * (m j : ℝ) + l) := hm j (mem_univ j)
  rcases lt_or_gt_of_ne h with hLess | hMore
  · have hkM : ((k j : ℤ) : ℝ) + 1 ≤ (m j : ℝ) := by
      exact_mod_cast (show k j + 1 ≤ m j by omega)
    have hMul := mul_le_mul_of_nonneg_left hkM hl.le
    nlinarith only [hk'.2, hm'.1, hMul]
  · have hmK : ((m j : ℤ) : ℝ) + 1 ≤ (k j : ℝ) := by
      exact_mod_cast (show m j + 1 ≤ k j by omega)
    have hMul := mul_le_mul_of_nonneg_left hmK hl.le
    nlinarith only [hm'.2, hk'.1, hMul]

end
end BoseEinstein

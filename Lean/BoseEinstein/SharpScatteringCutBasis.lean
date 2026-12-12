import BoseEinstein.SharpScatteringCutBathMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Countable bases for the cut (L²) measures -/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem countable_index_of_separable_hilbertBasis {H J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (B : HilbertBasis J ℂ H) : Countable J := by
  let U (i : J) := ball (B i) (1 / 3)
  have hDisjoint : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : dist x (B i) < 1 / 3 := hx
    have hy' : dist x (B j) < 1 / 3 := hy
    have hTriangle := dist_triangle (B i) x (B j)
    rw [dist_comm (B i) x, dist_eq_norm (B i) (B j)] at hTriangle
    have hOrth := norm_sub_sq (𝕜 := ℂ) (B i) (B j)
    rw [B.orthonormal.norm_eq_one i, B.orthonormal.norm_eq_one j,
      B.orthonormal.inner_eq_zero hij] at hOrth
    simp only [map_zero, mul_zero, sub_zero] at hOrth
    nlinarith only [hx', hy', hTriangle, hOrth, norm_nonneg (B i - B j),
      sq_nonneg (‖B i - B j‖ - 2 / 3)]
  exact hDisjoint.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
    (fun i ↦ ⟨B i, mem_ball_self (by norm_num)⟩)

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Finite measures on countably generated spaces have countably indexed
Hilbert bases in complex `L²`. -/
theorem exists_countable_finiteMeasureL2HilbertBasis :
    ∃ D : Set (Lp ℂ 2 μ), Countable D ∧ Nonempty (HilbertBasis D ℂ (Lp ℂ 2 μ)) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨D, B, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  exact ⟨D, countable_index_of_separable_hilbertBasis B, ⟨B⟩⟩

/-- The index set of a chosen countable Hilbert basis. -/
def finiteMeasureL2BasisIndex : Set (Lp ℂ 2 μ) :=
  (exists_countable_finiteMeasureL2HilbertBasis μ).choose

instance finiteMeasureL2BasisIndex_countable : Countable (finiteMeasureL2BasisIndex μ) :=
  (exists_countable_finiteMeasureL2HilbertBasis μ).choose_spec.1

/-- A countable Hilbert basis of a complex `L²` space. -/
def finiteMeasureL2HilbertBasis : HilbertBasis (finiteMeasureL2BasisIndex μ) ℂ (Lp ℂ 2 μ) :=
  (exists_countable_finiteMeasureL2HilbertBasis μ).choose_spec.2.some

variable {b : Box} {S : Finset (Fin b.particles)}

/-- In particular, the interior bath of every annular cut has a countable
Hilbert basis, including the empty bath. -/
def annularCutCartesianBathHilbertBasis (l : ℝ) (i : S) :
    HilbertBasis (finiteMeasureL2BasisIndex (annularCutCoordinateBathMeasure (annularCutRootMeasure l) i))
      ℂ (Lp ℂ 2 (annularCutCoordinateBathMeasure (annularCutRootMeasure l) i)) :=
  finiteMeasureL2HilbertBasis _

end
end BoseEinstein

import BoseEinstein.SparseProbeWarmUnitAnchorCover
import BoseEinstein.SparseProbeAnchorContactBudget

/-! Partition the already retained labels by the relative cell of the
anchor used in the current bath estimate. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped Classical

noncomputable section

theorem sparseProbe_sum_filter_anchorCell {J C X A : Type*} [Fintype C] [AddCommMonoid A]
    (roots : Finset J) (pos : J → X) (cell : C → Set X)
    (hDisj : Pairwise (fun c d ↦ Disjoint (cell c) (cell d)))
    (hCover : ∀ j ∈ roots, ∃ c, pos j ∈ cell c) (f : J → A) :
    (∑ j ∈ roots, f j) = ∑ c, ∑ j ∈ roots.filter (fun j ↦ pos j ∈ cell c), f j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨c, hc⟩ := hCover j hj
  rw [Finset.sum_eq_single c]
  · exact (ite_eq_left hc).symm
  · intro d _ hd
    exact ite_eq_right (fun h ↦ Set.disjoint_left.mp (hDisj hd) h hc)
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

/-- Applying the cell-specific anchor test again leaves the retained
labels exactly in their assigned relative cells. -/
theorem sparseProbeRetainedAnchorCell_eq_filter_of_pass {J I X : Type*} [Fintype J]
    (roots : Finset J) (cut : Fin 2 → J → X) (label : Fin 2 → Equiv.Perm J)
    (cell : I → Set X) (near : Set (X × X)) (M : ℕ) (d : Fin 2) (i : I)
    (hPass : ∀ j ∈ roots, ∀ d, sparseProbeAnchorPass cell near M (cut d) (label d j)) :
    sparseProbeRetainedAnchorCell roots cut label cell near M d i =
      roots.filter (fun j ↦ cut d (label d j) ∈ cell i) := by
  ext j
  simp only [sparseProbeRetainedAnchorCell, Finset.mem_filter, mem_sparseProbeGoodRoots]
  constructor
  · exact fun ⟨⟨hj, _⟩, hc⟩ ↦ ⟨hj, hc⟩
  · exact fun ⟨hj, hc⟩ ↦ ⟨⟨hj, hPass j hj⟩, hc⟩

/-- The actual midpoint label permutation gives an exact unit-cell
partition of the retained old roots at either anchor. -/
theorem sparseProbeWarm_sum_retainedAnchorCell {I A : Type*} [AddCommMonoid A] (b : Box) (k : ℕ)
    (old : CanonicalLoopSample b) (roots : Finset (Fin b.particles)) (d : Fin 2)
    (H : ℝ) (origin : I → Point) (i : I) (near : Set (Torus b.side × Torus b.side)) (M : ℕ)
    (hPass : ∀ c : SparseProbeAnchorOffset H, ∀ j ∈ roots, ∀ e : Fin 2,
      sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M old.2.1.1
        (sparseProbeWarmAnchorLabel b k e old j))
    (hInside : ∀ j ∈ roots, ∀ l,
      dist (localTorusPositionProject b.side (origin i) l) (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old j) l)
        ≤ 3 * H / 2) (f : Fin b.particles → A) :
    let active (c : SparseProbeAnchorOffset H) := sparseProbeRetainedAnchorCell roots (fun _ ↦ old.2.1.1)
      (fun e ↦ sparseProbeWarmAnchorLabel b k e old) (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c)
      near M d i
    (∑ j ∈ roots, f j) = ∑ c, ∑ j ∈ active c, f j := by
  intro active
  have hEq (c : SparseProbeAnchorOffset H) : active c = roots.filter (fun j ↦
      old.2.1.1 (sparseProbeWarmAnchorLabel b k d old j) ∈ sparseProbeRelativeAnchorCell b.side H (origin i) c) :=
    sparseProbeRetainedAnchorCell_eq_filter_of_pass roots (fun _ ↦ old.2.1.1)
      (fun e ↦ sparseProbeWarmAnchorLabel b k e old) _ near M d i (hPass c)
  simp_rw [hEq]
  exact sparseProbe_sum_filter_anchorCell roots (fun j ↦ old.2.1.1 (sparseProbeWarmAnchorLabel b k d old j))
    (sparseProbeRelativeAnchorCell b.side H (origin i)) (pairwise_disjoint_sparseProbeRelativeAnchorCell _ _ _)
    (fun j hj ↦ sparseProbeRelativeAnchorCell_cover _ _ (hInside j hj)) f

end
end BoseEinstein

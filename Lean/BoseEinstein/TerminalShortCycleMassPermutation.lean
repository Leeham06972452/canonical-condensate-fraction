import BoseEinstein.TerminalShortCycleMass
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Terminal-cube vertex counts for permutations

Fixed points count as cycles of length one. The cycle length of a vertex
is the cardinality of its full `SameCycle` class.
-/

namespace BoseEinstein

open scoped BigOperators
open Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertices in the prescribed region on cycles of length at most `P`. -/
def terminalShortCycleLabels (σ : Equiv.Perm α) (occupied : Finset α) (P : ℕ) : Finset α :=
  occupied.filter (fun i ↦ (Finset.univ.filter (σ.SameCycle i)).card ≤ P)

/-- Ordered pairs of the selected vertices lying on distinct permutation cycles. -/
def terminalDistinctPermutationCyclePairs (σ : Equiv.Perm α) (short : Finset α) : ℕ :=
  ∑ i ∈ short, (short.filter (fun j ↦ ¬ σ.SameCycle i j)).card

/-- At cutoff zero every vertex is excluded, since its cycle contains itself. -/
theorem terminalShortCycleLabels_zero (σ : Equiv.Perm α) (occupied : Finset α) :
    terminalShortCycleLabels σ occupied 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hpos : 0 < (Finset.univ.filter (σ.SameCycle i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rfl : i = i).sameCycle σ⟩⟩
  exact (Nat.not_le_of_lt hpos) (Finset.mem_filter.mp hi).2

/-- Exact split into pairs on different cycles and pairs on a common cycle,
including the pair of each vertex with itself. -/
theorem terminalCycleLabels_card_sq (σ : Equiv.Perm α) (short : Finset α) :
    short.card ^ 2 = terminalDistinctPermutationCyclePairs σ short +
      ∑ i ∈ short, (short.filter (σ.SameCycle i)).card := by
  have hpartition (i : α) : (short.filter (fun j ↦ ¬ σ.SameCycle i j)).card +
      (short.filter (σ.SameCycle i)).card = short.card := by
    have hdisj : Disjoint (short.filter (fun j ↦ ¬ σ.SameCycle i j))
        (short.filter (σ.SameCycle i)) := Finset.disjoint_left.mpr (fun _ h1 h2 ↦
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    by_cases h : σ.SameCycle i j <;> simp [h]
  rw [terminalDistinctPermutationCyclePairs, ← Finset.sum_add_distrib]
  simp_rw [hpartition]
  simp [pow_two]

/-- The same-cycle term in the second moment is bounded by `P` times the
single vertex count in the region. -/
theorem terminalShortCycleLabels_card_sq_le (σ : Equiv.Perm α) (occupied : Finset α) (P : ℕ) :
    let short := terminalShortCycleLabels σ occupied P
    short.card ^ 2 ≤ terminalDistinctPermutationCyclePairs σ short + P * short.card := by
  intro short
  rw [terminalCycleLabels_card_sq]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ short, P := by
      apply Finset.sum_le_sum
      intro i hi
      have hcutoff : (Finset.univ.filter (σ.SameCycle i)).card ≤ P :=
        (Finset.mem_filter.mp hi).2
      apply le_trans _ hcutoff
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    _ = _ := by simp [Nat.mul_comm]

end
end BoseEinstein

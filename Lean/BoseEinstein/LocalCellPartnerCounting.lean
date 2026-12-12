import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic

/-!
# Counting occupied cells and charging internal pairs
-/

namespace BoseEinstein

open Finset

noncomputable section

/-- The least label in the cell after excluding the distinguished particle. -/
def selectedCellPartner {ι : Type*} [LinearOrder ι] (s : Finset ι) (i : ι) : Option ι :=
  if h : (s.erase i).Nonempty then some ((s.erase i).min' h) else none

theorem selectedCellPartner_mem {ι : Type*} [LinearOrder ι] (s : Finset ι) {i j : ι}
    (h : selectedCellPartner s i = some j) : j ∈ s.erase i := by
  unfold selectedCellPartner at h
  split at h
  · next hs =>
    injection h with he
    rw [← he]
    exact min'_mem _ hs
  · contradiction

theorem selectedCellPartner_eq_some_iff {ι : Type*} [LinearOrder ι] (s : Finset ι) {i j : ι} :
    selectedCellPartner s i = some j ↔ j ∈ s.erase i ∧ ∀ k ∈ s.erase i, j ≤ k := by
  constructor
  · intro h
    refine ⟨selectedCellPartner_mem s h, ?_⟩
    unfold selectedCellPartner at h
    split at h
    · next hs =>
      injection h with he
      rw [← he]
      exact fun k hk ↦ min'_le _ _ hk
    · contradiction
  · rintro ⟨hj, hle⟩
    have hs : (s.erase i).Nonempty := ⟨j, hj⟩
    unfold selectedCellPartner
    rw [dite_eq_left hs]
    congr 1
    exact le_antisymm (min'_le _ _ hj) (hle _ (min'_mem _ hs))

theorem selectedCellPartner_isSome_iff_card {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {i : ι} (hi : i ∈ s) :
    (selectedCellPartner s i).isSome ↔ 2 ≤ s.card := by
  unfold selectedCellPartner
  have hh : (s.erase i).Nonempty ↔ 2 ≤ s.card := by
    rw [← card_pos, card_erase_of_mem hi]
    omega
  split <;> simp_all

/-- The number of distinguished labels with a partner is the occupation
of the cell when it contains at least two labels. -/
theorem card_filter_withCellPartner {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    (s.filter (fun i ↦ (selectedCellPartner s i).isSome)).card =
      if 2 ≤ s.card then s.card else 0 := by
  split
  · next hs =>
    have hEq : s.filter (fun i ↦ (selectedCellPartner s i).isSome) = s :=
      filter_true_of_mem (fun i hi ↦ (selectedCellPartner_isSome_iff_card s hi).2 hs)
    rw [hEq]
  · next hs =>
    have hEq : s.filter (fun i ↦ (selectedCellPartner s i).isSome) = ∅ :=
      filter_false_of_mem (fun i hi ↦ fun h ↦ hs ((selectedCellPartner_isSome_iff_card s hi).1 h))
    simp [hEq]

set_option maxHeartbeats 950000 in
/-- The charge from selecting one partner per distinguished particle in
disjoint cells is bounded by the total ordered pair interaction. -/
theorem sum_cellPartnerCharge_le_orderedPairs {ι C : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype C] (cells : C → Finset ι) (hd : Pairwise (fun c e ↦ Disjoint (cells c) (cells e)))
    (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    (∑ c, ∑ i ∈ cells c, (selectedCellPartner (cells c) i).elim 0 (W i)) ≤
      ∑ i, ∑ j ∈ (univ : Finset ι).erase i, W i j := by
  classical
  let T (i : ι) := ∑ j ∈ (univ : Finset ι).erase i, W i j
  have hT (i : ι) : 0 ≤ T i := Finset.sum_nonneg (fun _ _ ↦ hW _ _)
  have hOne (c : C) (i : ι) : (selectedCellPartner (cells c) i).elim 0 (W i) ≤ T i := by
    cases h : selectedCellPartner (cells c) i with
    | none => exact hT i
    | some j =>
      have hmem := mem_erase.1 (selectedCellPartner_mem (cells c) h)
      exact Finset.single_le_sum (f := W i) (fun k _ ↦ hW i k) (mem_erase.2 ⟨hmem.1, mem_univ j⟩)
  calc
    _ ≤ ∑ c, ∑ i ∈ cells c, T i := Finset.sum_le_sum (fun c _ ↦ Finset.sum_le_sum (fun i _ ↦ hOne c i))
    _ = ∑ i, ∑ c, if i ∈ cells c then T i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ ↦ ?_)
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ i, T i := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      by_cases h : ∃ c, i ∈ cells c
      · obtain ⟨c, hc⟩ := h
        have hEq : (∑ e, if i ∈ cells e then T i else 0) = T i := by
          rw [Finset.sum_eq_single c, ite_eq_left hc]
          · intro e _ he
            rw [ite_eq_right (fun hi ↦ (Finset.disjoint_left.1 (hd he) hi hc))]
          · simp
        exact hEq.le
      · have h₀ (c : C) : ¬i ∈ cells c := fun hi ↦ h ⟨c, hi⟩
        simpa only [ite_eq_right (h₀ _), Finset.sum_const_zero] using hT i

end
end BoseEinstein

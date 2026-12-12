import BoseEinstein.RootedPermutationCount
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Relabelling a rooted cycle as a consecutive block

The positions in the rooted word give consecutive labels on the cycle.
The closing permutation is a rotation on that block and an arbitrary
permutation on the remaining labels.
-/

namespace BoseEinstein

open Equiv.Perm

noncomputable section

abbrev rootedCycleLength {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) : ℕ :=
  (rootedCycleWord σ root).length

abbrev rootedCycleSet {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) : Set (Fin N) :=
  {j | j ∈ rootedCycleWord σ root}

theorem rootedCycleLength_pos {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    0 < rootedCycleLength σ root := by
  have h := congrArg List.length (rootedCycleWord_cons_tail σ root)
  simp only [List.length_cons] at h
  change 0 < (rootedCycleWord σ root).length
  omega

/-- The rooted word enumerates the labels in its cycle in their traversal order. -/
def rootedCycleIndexEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    Fin (rootedCycleLength σ root) ≃ rootedCycleSet σ root :=
  Equiv.ofBijective (fun i ↦ ⟨(rootedCycleWord σ root).get i, List.get_mem _ i⟩) ⟨by
    intro i j h
    apply Fin.ext
    exact (rootedCycleWord_nodup σ root).getElem_inj.mp (congrArg Subtype.val h), by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.property
    exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem rootedCycleIndexEquiv_zero {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    (rootedCycleIndexEquiv σ root ⟨0, rootedCycleLength_pos σ root⟩).val = root := by
  have h := congrArg List.head? (rootedCycleWord_cons_tail σ root)
  simp only [List.head?_eq_getElem?,
    List.getElem?_eq_getElem (rootedCycleLength_pos σ root)] at h
  exact (Option.some.inj h).symm

theorem rootedCycleLength_le {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    rootedCycleLength σ root ≤ N := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun x ↦ (rootedCycleIndexEquiv σ root x).val)
    (Subtype.val_injective.comp (rootedCycleIndexEquiv σ root).injective)

private theorem card_rootedCycleComplement {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    Fintype.card ((rootedCycleSet σ root)ᶜ : Set (Fin N)) = N - rootedCycleLength σ root := by
  classical
  rw [Fintype.card_compl_set, Fintype.card_fin, ← Fintype.card_congr (rootedCycleIndexEquiv σ root),
    Fintype.card_fin]

/-- The complement of the rooted cycle reindexed as an ordinary particle sector. -/
def rootedBathIndexEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    Fin (N - rootedCycleLength σ root) ≃ ((rootedCycleSet σ root)ᶜ : Set (Fin N)) := by
  classical
  exact (Fintype.equivFinOfCardEq (card_rootedCycleComplement σ root)).symm

/-- Reindex the bath, followed by the ordered labels of the cycle. -/
def rootedCyclePartitionEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    Fin (N - rootedCycleLength σ root) ⊕ Fin (rootedCycleLength σ root) ≃ Fin N := by
  classical
  exact ((rootedBathIndexEquiv σ root).sumCongr (rootedCycleIndexEquiv σ root)).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (rootedCycleSet σ root)))

@[simp] theorem rootedCyclePartitionEquiv_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N)
    (i : Fin (N - rootedCycleLength σ root)) :
    rootedCyclePartitionEquiv σ root (.inl i) = (rootedBathIndexEquiv σ root i).val :=
  rfl

@[simp] theorem rootedCyclePartitionEquiv_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N)
    (i : Fin (rootedCycleLength σ root)) :
    rootedCyclePartitionEquiv σ root (.inr i) = (rootedCycleIndexEquiv σ root i).val :=
  rfl

/-- The closing permutation restricted to the complementary particle sector. -/
def rootedBathPermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    Equiv.Perm (Fin (N - rootedCycleLength σ root)) :=
  (rootedBathIndexEquiv σ root).symm.permCongr (σ.subtypePerm (fun x ↦ by
    change σ x ∉ rootedCycleWord σ root ↔ x ∉ rootedCycleWord σ root
    simp only [mem_rootedCycleWord_iff, sameCycle_apply_right]))

theorem apply_rootedCyclePartitionEquiv_inl {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N)
    (i : Fin (N - rootedCycleLength σ root)) :
    σ (rootedCyclePartitionEquiv σ root (.inl i)) =
      rootedCyclePartitionEquiv σ root (.inl (rootedBathPermutation σ root i)) := by
  simp [rootedBathPermutation, Equiv.permCongr_apply]

private theorem finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last n
    · simp [hi]
    · rw [ite_eq_right hi, Nat.mod_eq_of_lt]
      have h := Fin.val_lt_last hi
      omega

theorem apply_rootedCyclePartitionEquiv_inr {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N)
    (i : Fin (rootedCycleLength σ root)) :
    σ (rootedCyclePartitionEquiv σ root (.inr i)) =
      rootedCyclePartitionEquiv σ root (.inr (finRotate (rootedCycleLength σ root) i)) := by
  let l := rootedCycleWord σ root
  have hi : l.get i ∈ l := List.get_mem l i
  have h : σ (l.get i) = l.formPerm (l.get i) := by
    dsimp only [l]
    rw [formPerm_rootedCycleWord, cycleOf_apply,
      ite_eq_left ((mem_rootedCycleWord_iff σ root _).mp hi)]
  change σ (l.get i) = l.get (finRotate l.length i)
  rw [h]
  simp only [List.get_eq_getElem]
  rw [List.formPerm_apply_getElem l (rootedCycleWord_nodup σ root) i.val i.isLt]
  congr 1
  exact (finRotate_val_mod i).symm

end
end BoseEinstein

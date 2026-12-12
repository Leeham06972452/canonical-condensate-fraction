import BoseEinstein.RootedCycleCoordinates

/-!
# Cycle coordinates for a fixed ordered tail

The relabelling of the bath depends on the ordered cycle labels and not
on the permutation of the bath. This makes summation over bath
permutations the ordinary canonical permutation sum.
-/

namespace BoseEinstein

noncomputable section

private def rootedTailPieces {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) : RootedCyclePieces root :=
  ⟨l.val, l.property.1, π⟩

private def rootedTailBasePermutation {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    Equiv.Perm (Fin N) :=
  rootedCycleCombine (rootedTailPieces l (Equiv.refl _))

private theorem rootedTailBase_word {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    rootedCycleWord (rootedTailBasePermutation l) root = root :: l.val :=
  rootedCycleWord_combine (rootedTailPieces l (Equiv.refl _))

private theorem rootedTailBase_length {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    rootedCycleLength (rootedTailBasePermutation l) root = n + 1 := by
  change (rootedCycleWord (rootedTailBasePermutation l) root).length = n + 1
  have h : l.val.length = n := by simpa only [Nat.add_sub_cancel] using l.property.2
  rw [rootedTailBase_word, List.length_cons, h]

/-- The same bath relabelling is used for every bath permutation at this tail. -/
def rootedTailBathIndexEquiv {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    Fin (N - (n + 1)) ≃ {i : Fin N // i ∉ root :: l.val} :=
  (finCongr (congrArg (fun k ↦ N - k) (rootedTailBase_length l).symm)).trans
    ((rootedBathIndexEquiv (rootedTailBasePermutation l) root).trans
      (Equiv.subtypeEquivRight (fun i ↦ by
        change i ∉ rootedCycleWord (rootedTailBasePermutation l) root ↔ i ∉ root :: l.val
        rw [rootedTailBase_word])))

/-- The complete label partition determined by the order of the rooted cycle. -/
def rootedTailLabelEquiv {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    Fin (N - (n + 1)) ⊕ Fin (n + 1) ≃ Fin N :=
  ((finCongr (congrArg (fun k ↦ N - k) (rootedTailBase_length l).symm)).sumCongr
    (finCongr (rootedTailBase_length l).symm)).trans
    (rootedCyclePartitionEquiv (rootedTailBasePermutation l) root)

@[simp] theorem rootedTailLabelEquiv_inl {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (i : Fin (N - (n + 1))) :
    rootedTailLabelEquiv l (.inl i) = (rootedTailBathIndexEquiv l i).val :=
  rfl

@[simp] theorem rootedTailLabelEquiv_root {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1)) :
    rootedTailLabelEquiv l (.inr 0) = root := by
  have he : (finCongr (rootedTailBase_length l).symm) (0 : Fin (n + 1)) =
      ⟨0, rootedCycleLength_pos (rootedTailBasePermutation l) root⟩ := Fin.ext rfl
  change (rootedCycleIndexEquiv (rootedTailBasePermutation l) root
    (finCongr (rootedTailBase_length l).symm 0)).val = root
  rw [he, rootedCycleIndexEquiv_zero]

theorem rootedTailLabelEquiv_bath_apply {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) (i : Fin (N - (n + 1))) :
    rootedCycleCombine ⟨l.val, l.property.1, π⟩ (rootedTailLabelEquiv l (.inl i)) =
      rootedTailLabelEquiv l (.inl ((rootedTailBathIndexEquiv l).symm.permCongr π i)) := by
  rw [rootedTailLabelEquiv_inl, rootedTailLabelEquiv_inl,
    rootedCycleCombine_apply_not_mem _ (rootedTailBathIndexEquiv l i).property]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem finCongr_finRotate {m n : ℕ} (h : m = n) (i : Fin m) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst n
  rfl

theorem rootedTailLabelEquiv_cycle_apply {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) (i : Fin (n + 1)) :
    rootedCycleCombine ⟨l.val, l.property.1, π⟩ (rootedTailLabelEquiv l (.inr i)) =
      rootedTailLabelEquiv l (.inr (finRotate (n + 1) i)) := by
  let F := rootedTailBasePermutation l
  let e := rootedCyclePartitionEquiv F root
  let j := finCongr (rootedTailBase_length l).symm
  have hx : e (.inr (j i)) ∈ root :: l.val := by
    rw [← rootedTailBase_word l]
    exact (rootedCycleIndexEquiv F root (j i)).property
  change rootedCycleCombine ⟨l.val, l.property.1, π⟩ (e (.inr (j i))) =
    e (.inr (j (finRotate (n + 1) i)))
  calc
    _ = F (e (.inr (j i))) := by
      rw [rootedCycleCombine_apply_mem _ hx]
      exact (rootedCycleCombine_apply_mem (rootedTailPieces l (Equiv.refl _)) hx).symm
    _ = e (.inr (finRotate (rootedCycleLength F root) (j i))) :=
      apply_rootedCyclePartitionEquiv_inr F root (j i)
    _ = _ := congrArg (fun u ↦ e (.inr u)) (finCongr_finRotate (rootedTailBase_length l).symm i).symm

end
end BoseEinstein

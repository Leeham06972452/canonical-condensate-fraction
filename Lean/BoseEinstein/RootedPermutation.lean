import Mathlib.GroupTheory.Perm.Cycle.Concrete
import BoseEinstein.RootedCycleCount

/-!
# Splitting off a distinguished cycle

A labelled permutation is equivalent to the ordered cycle starting
at a specified root together with a permutation of the remaining
labels. Fixed points are represented by singleton cycles.
-/

namespace BoseEinstein

open Equiv.Perm

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The ordered orbit through the root, counting a fixed point once. -/
def rootedCycleWord (f : Equiv.Perm α) (root : α) : List α :=
  if f root = root then [root] else f.toList root

theorem rootedCycleWord_nodup (f : Equiv.Perm α) (root : α) :
    (rootedCycleWord f root).Nodup := by
  by_cases h : f root = root
  · simp [rootedCycleWord, h]
  · simpa only [rootedCycleWord, ite_eq_right h] using nodup_toList f root

theorem mem_rootedCycleWord_iff (f : Equiv.Perm α) (root x : α) :
    x ∈ rootedCycleWord f root ↔ f.SameCycle root x := by
  by_cases h : f root = root
  · rw [rootedCycleWord, ite_eq_left h, List.mem_singleton]
    constructor
    · rintro rfl
      exact SameCycle.refl _ _
    · rintro ⟨k, hk⟩
      rw [zpow_apply_eq_self_of_apply_eq_self h] at hk
      exact hk.symm
  · rw [rootedCycleWord, ite_eq_right h, mem_toList_iff, and_iff_left (mem_support.mpr h)]

private theorem rootedCycleWord_head? (f : Equiv.Perm α) (root : α) :
    (rootedCycleWord f root).head? = some root := by
  by_cases hf : f root = root
  · simp [rootedCycleWord, hf]
  · rw [rootedCycleWord, ite_eq_right hf]
    have h := toList_getElem_zero f root (mem_support.mpr hf)
    cases he : f.toList root with
    | nil =>
      have hp := length_toList_pos_of_mem_support f root (mem_support.mpr hf)
      simp [he] at hp
    | cons r l =>
      simpa only [he, List.getElem_cons_zero, List.head?_cons, Option.some.injEq] using h

theorem rootedCycleWord_cons_tail (f : Equiv.Perm α) (root : α) :
    root :: (rootedCycleWord f root).tail = rootedCycleWord f root := by
  have h := rootedCycleWord_head? f root
  cases he : rootedCycleWord f root with
  | nil => simp [he] at h
  | cons r l =>
    simp only [he, List.head?_cons, Option.some.injEq] at h
    subst r
    rfl

theorem formPerm_rootedCycleWord (f : Equiv.Perm α) (root : α) :
    (rootedCycleWord f root).formPerm = f.cycleOf root := by
  by_cases h : f root = root
  · rw [rootedCycleWord, ite_eq_left h, List.formPerm_singleton, (cycleOf_eq_one_iff f).mpr h]
  · rw [rootedCycleWord, ite_eq_right h, formPerm_toList]

/-- Ordered nonroot labels of the distinguished cycle and a permutation
of the complement of that cycle. -/
structure RootedCyclePieces (root : α) where
  otherLabels : List α
  nodup : (root :: otherLabels).Nodup
  bath : Equiv.Perm {x : α // x ∉ root :: otherLabels}

def rootedCycleCombine {root : α} (p : RootedCyclePieces root) : Equiv.Perm α := by
  classical
  exact (root :: p.otherLabels).formPerm * Equiv.Perm.ofSubtype p.bath

omit [Fintype α] in
theorem rootedCycleCombine_apply_mem {root : α} (p : RootedCyclePieces root) {x : α}
    (hx : x ∈ root :: p.otherLabels) :
    rootedCycleCombine p x = (root :: p.otherLabels).formPerm x := by
  classical
  have he : Equiv.Perm.ofSubtype p.bath x = x :=
    ofSubtype_apply_of_not_mem (a := x) p.bath (not_not_intro hx)
  rw [rootedCycleCombine, Equiv.Perm.mul_apply, he]

omit [Fintype α] in
theorem rootedCycleCombine_apply_not_mem {root : α} (p : RootedCyclePieces root) {x : α}
    (hx : x ∉ root :: p.otherLabels) :
    rootedCycleCombine p x = p.bath ⟨x, hx⟩ := by
  classical
  have he : Equiv.Perm.ofSubtype p.bath x = p.bath ⟨x, hx⟩ := ofSubtype_apply_of_mem p.bath hx
  rw [rootedCycleCombine, Equiv.Perm.mul_apply, he]
  exact List.formPerm_apply_of_notMem (p.bath ⟨x, hx⟩).property

def rootedCycleSplit (f : Equiv.Perm α) (root : α) : RootedCyclePieces root where
  otherLabels := (rootedCycleWord f root).tail
  nodup := by rw [rootedCycleWord_cons_tail]; exact rootedCycleWord_nodup f root
  bath := f.subtypePerm (fun x ↦ by
    rw [rootedCycleWord_cons_tail]
    simp only [mem_rootedCycleWord_iff, sameCycle_apply_right])

theorem rootedCycleCombine_split (f : Equiv.Perm α) (root : α) :
    rootedCycleCombine (rootedCycleSplit f root) = f := by
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ root :: (rootedCycleSplit f root).otherLabels
  · rw [rootedCycleCombine_apply_mem _ hx]
    change x ∈ root :: (rootedCycleWord f root).tail at hx
    rw [rootedCycleWord_cons_tail, mem_rootedCycleWord_iff] at hx
    change (root :: (rootedCycleWord f root).tail).formPerm x = f x
    rw [rootedCycleWord_cons_tail, formPerm_rootedCycleWord, cycleOf_apply, ite_eq_left hx]
  · rw [rootedCycleCombine_apply_not_mem _ hx]
    rfl

omit [DecidableEq α] in
private theorem sameCycle_iff_nat_pow (f : Equiv.Perm α) (x y : α) :
    f.SameCycle x y ↔ ∃ k : ℕ, (f ^ k) x = y := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hk⟩

/-- Recombination recovers the exact order of the rooted cycle. -/
theorem rootedCycleWord_combine {root : α} (p : RootedCyclePieces root) :
    rootedCycleWord (rootedCycleCombine p) root = root :: p.otherLabels := by
  let l := root :: p.otherLabels
  let f := rootedCycleCombine p
  let g := l.formPerm
  have hOn (x : α) (hx : x ∈ l) : f x = g x := rootedCycleCombine_apply_mem p hx
  have hroot : root ∈ l := List.mem_cons_self
  by_cases hl : 2 ≤ l.length
  · have hL : g.toList root = l := by
      exact toList_formPerm_nontrivial l hl p.nodup
    have hgS : root ∈ g.support := two_le_length_toList_iff_mem_support.mp (by rw [hL]; exact hl)
    have hfS : root ∈ f.support := by
      rw [mem_support, hOn root hroot, ← mem_support]
      exact hgS
    have hpow (n : ℕ) : (f ^ n) root = (g ^ n) root := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        apply hOn
        rw [← hL]
        exact (pow_apply_mem_toList_iff_mem_support (p := g) (x := root) (n := n)).mpr hgS
    have hsame (x : α) : f.SameCycle root x ↔ g.SameCycle root x := by
      rw [sameCycle_iff_nat_pow, sameCycle_iff_nat_pow]
      simp_rw [hpow]
    have hfin : (f.toList root).toFinset = (g.toList root).toFinset := by
      ext x
      simp only [List.mem_toFinset, mem_toList_iff, hsame, hfS, hgS, and_true]
    have hlength : (f.toList root).length = (g.toList root).length := by
      have h := congrArg Finset.card hfin
      simpa only [List.toFinset_card_of_nodup (nodup_toList f root), List.toFinset_card_of_nodup (nodup_toList g root)] using h
    have hlist : f.toList root = g.toList root := by
      apply List.ext_getElem hlength
      intro n hn hf'
      rw [getElem_toList, getElem_toList, hpow]
    change rootedCycleWord f root = l
    rw [rootedCycleWord, ite_eq_right (mem_support.mp hfS), hlist, hL]
  · have hnil : p.otherLabels = [] := by
      have hlen : p.otherLabels.length = 0 := by
        change ¬ 2 ≤ (root :: p.otherLabels).length at hl
        simpa only [List.length_cons, Nat.succ_le_succ_iff, not_le, Nat.lt_one_iff] using hl
      exact List.length_eq_zero_iff.mp hlen
    have hl' : l = [root] := by
      change root :: p.otherLabels = [root]
      rw [hnil]
    have hfix : f root = root := by rw [hOn root hroot]; change l.formPerm root = _; simp [hl']
    change rootedCycleWord f root = l
    rw [rootedCycleWord, ite_eq_left hfix, hl']

theorem rootedCycleCombine_injective (root : α) :
    Function.Injective (rootedCycleCombine (root := root)) := by
  rintro ⟨l, hl, s⟩ ⟨m, hm, t⟩ h
  have he := congrArg (fun f ↦ rootedCycleWord f root) h
  rw [rootedCycleWord_combine, rootedCycleWord_combine] at he
  obtain rfl : l = m := (List.cons.inj he).2
  have ht : s = t := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have he := DFunLike.congr_fun h x.val
    rw [rootedCycleCombine_apply_not_mem _ x.property, rootedCycleCombine_apply_not_mem _ x.property] at he
    exact he
  subst t
  rfl

/-- A permutation is a rooted cycle and an independent bath permutation. -/
def rootedCycleEquiv (root : α) : Equiv.Perm α ≃ RootedCyclePieces root where
  toFun f := rootedCycleSplit f root
  invFun := rootedCycleCombine
  left_inv f := rootedCycleCombine_split f root
  right_inv p := rootedCycleCombine_injective root (rootedCycleCombine_split (rootedCycleCombine p) root)

end
end BoseEinstein

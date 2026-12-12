import BoseEinstein.RootedPermutation
import Mathlib.Data.List.OfFn

/-!
# Counting actual permutations with a given rooted cycle length

The ordered rooted words and bath permutations are equivalent to the
permutations in the corresponding cycle-length class. This transfers
the factorial count to the labelled path sum.
-/

namespace BoseEinstein

open scoped Nat

noncomputable section

abbrev RootedTail {N : ℕ} (root : Fin N) (k : ℕ) :=
  {l : List (Fin N) // (root :: l).Nodup ∧ l.length = k - 1}

private def rootedTailLabels {N : ℕ} (root : Fin N) (k : ℕ) :
    RootedTail root k ≃ RootedCycleLabels root k where
  toFun l :=
    { toFun i := by
        have hi : i.val < l.val.length := by rw [l.property.2]; exact i.isLt
        let j : Fin l.val.length := ⟨i.val, hi⟩
        refine ⟨l.val.get j, ?_⟩
        intro he
        have hmem := List.get_mem l.val j
        rw [he] at hmem
        exact (List.nodup_cons.mp l.property.1).1 hmem
      inj' := by
        intro i j hij
        apply Fin.ext
        exact (List.nodup_cons.mp l.property.1).2.getElem_inj.mp (congrArg Subtype.val hij) }
  invFun w := ⟨List.ofFn (fun i ↦ (w i).val), List.nodup_cons.mpr ⟨by
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      exact (w i).property hi,
      List.nodup_ofFn.mpr (Subtype.val_injective.comp w.injective)⟩,
    List.length_ofFn⟩
  left_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · exact List.length_ofFn.trans l.property.2.symm
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      rfl
  right_inv w := by
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    change (List.ofFn (fun j ↦ (w j).val)).get _ = (w i).val
    rw [List.get_eq_getElem, List.getElem_ofFn]

private theorem mem_range_rootedTailLabels_iff {N : ℕ} {root : Fin N} {k : ℕ}
    (l : RootedTail root k) (x : {i : Fin N // i ≠ root}) :
    x ∈ Set.range (rootedTailLabels root k l) ↔ x.val ∈ l.val := by
  constructor
  · rintro ⟨i, rfl⟩
    exact List.get_mem _ _
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    have hit : i.val < k - 1 := lt_of_lt_of_eq i.isLt l.property.2
    refine ⟨⟨i.val, hit⟩, Subtype.ext ?_⟩
    exact hi

private def rootedTailBathEquiv {N : ℕ} {root : Fin N} {k : ℕ} (l : RootedTail root k) :
    {x : Fin N // x ∉ root :: l.val} ≃ CycleBathLabels (rootedTailLabels root k l) where
  toFun x := by
    have hx := x.property
    rw [List.mem_cons, not_or] at hx
    refine ⟨⟨x.val, hx.1⟩, ?_⟩
    exact fun h ↦ hx.2 ((mem_range_rootedTailLabels_iff l _).mp h)
  invFun x := by
    refine ⟨x.val.val, ?_⟩
    rw [List.mem_cons, not_or]
    exact ⟨x.val.property, fun h ↦ x.property ((mem_range_rootedTailLabels_iff l x.val).mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rootedPiecesLengthEquiv {N : ℕ} (root : Fin N) (k : ℕ) :
    {p : RootedCyclePieces root // p.otherLabels.length = k - 1} ≃
      Σ l : RootedTail root k, Equiv.Perm {x : Fin N // x ∉ root :: l.val} where
  toFun p := ⟨⟨p.val.otherLabels, p.val.nodup, p.property⟩, p.val.bath⟩
  invFun p := ⟨⟨p.1.val, p.1.property.1, p.2⟩, p.1.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {N : ℕ} (root : Fin N) (k : ℕ) : Fintype (RootedTail root k) :=
  Fintype.ofEquiv (RootedCycleLabels root k) (rootedTailLabels root k).symm

theorem card_rootedTail {N : ℕ} (root : Fin N) (k : ℕ) :
    Fintype.card (RootedTail root k) = (N - 1).descFactorial (k - 1) :=
  (Fintype.card_congr (rootedTailLabels root k)).trans (card_rootedCycleLabels root k)

/-- Ordered labels after the root, together with a permutation of their complement. -/
def rootedPermutationTailEquiv {N : ℕ} (root : Fin N) {k : ℕ} (hk : 0 < k) :
    {f : Equiv.Perm (Fin N) // (rootedCycleWord f root).length = k} ≃
      Σ l : RootedTail root k, Equiv.Perm {i : Fin N // i ∉ root :: l.val} := by
  let F : {f : Equiv.Perm (Fin N) // (rootedCycleWord f root).length = k} ≃
      {p : RootedCyclePieces root // p.otherLabels.length = k - 1} :=
    (rootedCycleEquiv root).subtypeEquiv (fun f ↦ by
      change (rootedCycleWord f root).length = k ↔ (rootedCycleWord f root).tail.length = k - 1
      have h := congrArg List.length (rootedCycleWord_cons_tail f root)
      simp only [List.length_cons] at h
      omega)
  exact F.trans (rootedPiecesLengthEquiv root k)

@[simp] theorem rootedPermutationTailEquiv_symm_val {N k : ℕ} (root : Fin N) (hk : 0 < k)
    (l : RootedTail root k) (τ : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) :
    ((rootedPermutationTailEquiv root hk).symm ⟨l, τ⟩).val =
      rootedCycleCombine ⟨l.val, l.property.1, τ⟩ :=
  rfl

/-- Bijection from actual permutations to the ordered labels and bath
permutation used in the rooted cycle expansion. -/
def rootedPermutationLabelsEquiv {N : ℕ} (root : Fin N) {k : ℕ} (hk : 0 < k) :
    {f : Equiv.Perm (Fin N) // (rootedCycleWord f root).length = k} ≃
      Σ w : RootedCycleLabels root k, Equiv.Perm (CycleBathLabels w) :=
  (rootedPermutationTailEquiv root hk).trans
    (Equiv.sigmaCongr (rootedTailLabels root k) (fun l ↦ (rootedTailBathEquiv l).permCongr))

theorem card_permutations_with_rootedCycleLength {N k : ℕ} (root : Fin N) (hk : 0 < k) (hkN : k ≤ N) :
    Fintype.card {f : Equiv.Perm (Fin N) // (rootedCycleWord f root).length = k} = (N - 1)! := by
  classical
  rw [Fintype.card_congr (rootedPermutationLabelsEquiv root hk), card_rootedCycle_with_bath root hk hkN]

end
end BoseEinstein

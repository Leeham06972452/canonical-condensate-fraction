import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Inclusion-exclusion polarization of a finite position product
-/

namespace BoseEinstein

open Finset Function
open scoped BigOperators

private theorem mem_finset_inf_iff {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    (s : Finset I) (B : I → Finset J) (a : J) : a ∈ s.inf B ↔ ∀ i ∈ s, a ∈ B i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.inf_insert, ih]

/-- Summed permutation products are linear combinations of diagonal
products of partial sums. -/
theorem sum_perm_prod_eq_alternating_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → I → ℝ) :
    (∑ σ : Equiv.Perm I, ∏ i, f i (σ i)) =
      ∑ t ∈ (univ : Finset I).powerset, (-1 : ℝ) ^ t.card * ∏ i, ∑ j ∈ tᶜ, f i j := by
  classical
  let P (a : I → I) := ∏ i, f i (a i)
  let B (j : I) : Finset (I → I) := univ.filter (fun a ↦ ¬ ∃ i, a i = j)
  let G : Finset (I → I) := (univ : Finset I).inf (fun i ↦ (B i)ᶜ)
  have hG (a : I → I) : a ∈ G ↔ Function.Surjective a := by
    simp only [G, mem_finset_inf_iff, Finset.mem_univ, forall_true_left, Finset.mem_compl,
      B, Finset.mem_filter, true_and, not_not]
    rfl
  let e : Equiv.Perm I ≃ G := {
    toFun σ := ⟨σ, (hG _).mpr σ.surjective⟩
    invFun a := Equiv.ofBijective a.val ⟨Finite.injective_iff_surjective.mpr ((hG _).mp a.property),
      (hG _).mp a.property⟩
    left_inv _ := by ext; rfl
    right_inv _ := rfl }
  have hP : (∑ σ : Equiv.Perm I, ∏ i, f i (σ i)) = ∑ a ∈ G, P a := by
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans (Finset.sum_attach G P)
  have hTerm (t : Finset I) :
      (∑ a ∈ t.inf B, P a) = ∏ i, ∑ j ∈ tᶜ, f i j := by
    let F (i j : I) := if j ∈ tᶜ then f i j else 0
    have hSum (i : I) : (∑ j ∈ tᶜ, f i j) = ∑ j, F i j := by
      change _ = ∑ j, if j ∈ tᶜ then f i j else 0
      rw [← Finset.sum_filter]
      rw [show univ.filter (fun j ↦ j ∈ tᶜ) = tᶜ by ext j; simp]
    simp_rw [hSum, Fintype.prod_sum F]
    have hh (a : I → I) : (∏ i, F i (a i)) = if ∀ i, a i ∈ tᶜ then P a else 0 := by
      by_cases he : ∀ i, a i ∈ tᶜ
      · simp only [ite_eq_left he, P, F, ite_eq_left (he _)]
      · obtain ⟨i, hi⟩ := not_forall.mp he
        rw [ite_eq_right he]
        exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp_rw [hh, ← Finset.sum_filter]
    have hFilter : t.inf B = univ.filter (fun a : I → I ↦ ∀ i, a i ∈ tᶜ) := by
      ext a
      simp only [mem_finset_inf_iff, B, mem_filter, mem_univ, true_and, mem_compl]
      constructor
      · intro ht i hi
        exact ht _ hi ⟨i, rfl⟩
      · rintro ha j hj ⟨i, rfl⟩
        exact ha i hj
    rw [hFilter]
  rw [hP, show G = (univ : Finset I).inf (fun i ↦ (B i)ᶜ) from rfl,
    inclusion_exclusion_sum_inf_compl]
  apply Finset.sum_congr rfl
  intro t _
  rw [hTerm, zsmul_eq_mul]
  norm_cast

end BoseEinstein


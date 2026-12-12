import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# Balanced sublists of fine sites

If a type of failure occupies at least a fraction `1 / d` of a
balanced list, one can retain a balanced sublist of failures of size
at least the fraction `1 / (4 * d ^ 2)` of the original list.
-/

namespace BoseEinstein

open scoped BigOperators

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- A balanced list contains the same number of fine sites in each
represented parent. -/
def OpenArmBalanced (S : Finset J) (parent : J → I) : Prop :=
  ∃ m : ℕ, ∀ i ∈ S.image parent, (S.filter (fun j ↦ parent j = i)).card = m

/-- A dense subset of a balanced list contains a large balanced sublist. -/
theorem exists_openArmBalanced_subset_of_card_le {S F : Finset J} (parent : J → I)
    (hS : OpenArmBalanced S parent) (hF : F ⊆ S) {d : ℕ} (hd : 0 < d)
    (hDense : S.card ≤ d * F.card) :
    ∃ T ⊆ F, OpenArmBalanced T parent ∧ S.card ≤ (4 * d ^ 2) * T.card := by
  classical
  rcases hS with ⟨m, hm⟩
  let R := S.image parent
  let cells (A : Finset J) (i : I) := A.filter (fun j ↦ parent j = i)
  have hDisj (A : Finset J) :
      (↑R : Set I).PairwiseDisjoint (cells A) := by
    intro i _ k _ hik
    exact Finset.disjoint_left.mpr fun j hj hk ↦
      hik ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)
  have hCard (A : Finset J) (hA : A ⊆ S) :
      A.card = ∑ i ∈ R, (cells A i).card :=
    Finset.card_eq_sum_card_fiberwise (f := parent)
      (fun _ hj ↦ Finset.mem_image_of_mem parent (hA hj))
  have hSCard : S.card = R.card * m := by
    rw [hCard S subset_rfl, Finset.sum_congr rfl (fun i hi ↦ hm i hi),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  by_cases hm₀ : m = 0
  · refine ⟨∅, Finset.empty_subset _, ⟨0, by simp⟩, ?_⟩
    simp [hSCard, hm₀]
  let H := R.filter fun i ↦ m ≤ (2 * d) * (cells F i).card
  have hHR : H ⊆ R := Finset.filter_subset _ _
  have hM (i : I) (hi : i ∈ R) : (cells F i).card ≤ m :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hF)).trans_eq (hm i hi)
  have hHCount (i : I) (hi : i ∈ H) : m ≤ (2 * d) * (cells F i).card :=
    (Finset.mem_filter.mp hi).2
  have hMany : R.card ≤ (2 * d) * H.card := by
    by_contra! hFew
    have hBound (i : I) (hi : i ∈ R) :
        (2 * d) * (cells F i).card ≤ (if i ∈ H then (2 * d) * m else 0) + m := by
      by_cases hiH : i ∈ H
      · simpa [hiH] using (Nat.mul_le_mul_left (2 * d) (hM i hi)).trans (Nat.le_add_right _ _)
      · have hl : ¬ m ≤ (2 * d) * (cells F i).card := fun h ↦
          hiH (Finset.mem_filter.mpr ⟨hi, h⟩)
        simpa only [hiH, ite_false, zero_add] using (Nat.lt_of_not_ge hl).le
    have hSum : (∑ i ∈ R, if i ∈ H then (2 * d) * m else 0) =
        H.card * ((2 * d) * m) := by
      rw [← Finset.sum_filter]
      have heq : R.filter (fun i ↦ i ∈ H) = H := by
        ext i
        exact ⟨fun hi ↦ (Finset.mem_filter.mp hi).2,
          fun hi ↦ Finset.mem_filter.mpr ⟨hHR hi, hi⟩⟩
      rw [heq, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have hStrict : H.card * ((2 * d) * m) < R.card * m := by
      rw [← Nat.mul_assoc, Nat.mul_comm H.card (2 * d)]
      exact Nat.mul_lt_mul_of_pos_right hFew (Nat.pos_of_ne_zero hm₀)
    have hImpossible : 2 * S.card < 2 * S.card := calc
      _ ≤ 2 * (d * F.card) := Nat.mul_le_mul_left 2 hDense
      _ = ∑ i ∈ R, (2 * d) * (cells F i).card := by
        rw [hCard F hF, ← Nat.mul_assoc, Finset.mul_sum]
      _ ≤ ∑ i ∈ R, ((if i ∈ H then (2 * d) * m else 0) + m) :=
        Finset.sum_le_sum hBound
      _ = H.card * ((2 * d) * m) + R.card * m := by
        rw [Finset.sum_add_distrib, hSum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ < R.card * m + R.card * m := Nat.add_lt_add_right hStrict _
      _ = 2 * S.card := by rw [hSCard, two_mul]
    exact (Nat.lt_irrefl _) hImpossible
  have hExists : ∃ k : ℕ, m ≤ (2 * d) * k := by
    refine ⟨m, ?_⟩
    have hTwo : 1 ≤ 2 * d := by omega
    simpa using Nat.mul_le_mul_right m hTwo
  let k := Nat.find hExists
  have hk : m ≤ (2 * d) * k := Nat.find_spec hExists
  have hChoose (i : I) (hi : i ∈ H) :
      ∃ A ⊆ cells F i, A.card = k :=
    Finset.exists_subset_card_eq (Nat.find_min' hExists (hHCount i hi))
  choose A hAS hAC using hChoose
  let B (i : I) := if hi : i ∈ H then A i hi else ∅
  have hSub (i : I) (hi : i ∈ H) : B i ⊆ cells F i := by
    simpa only [B, dite_eq_left hi] using hAS i hi
  have hBCard (i : I) (hi : i ∈ H) : (B i).card = k := by
    simpa only [B, dite_eq_left hi] using hAC i hi
  let T := H.biUnion B
  have hImage (i : I) (hi : i ∈ T.image parent) : i ∈ H := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a, ha, hja⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp (hSub a ha hja)).2.symm ▸ ha
  have hFiber (i : I) (hi : i ∈ H) : cells T i = B i := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjT, hjI⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, ha, hjA⟩ := Finset.mem_biUnion.mp hjT
      have heq := (Finset.mem_filter.mp (hSub a ha hjA)).2.symm.trans hjI
      simpa only [heq] using hjA
    · intro hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hi, hj⟩, (Finset.mem_filter.mp (hSub i hi hj)).2⟩
  have hTCard : T.card = H.card * k := by
    have hBDisj : (↑H : Set I).PairwiseDisjoint B := fun i hi j hj hij ↦
      (hDisj F (hHR hi) (hHR hj) hij).mono (hSub i hi) (hSub j hj)
    dsimp only [T]
    rw [Finset.card_biUnion hBDisj, Finset.sum_congr rfl hBCard,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  refine ⟨T, ?_, ⟨k, fun i hi ↦ ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp (hSub i hi hij)).1
  · change (cells T i).card = k
    rw [hFiber i (hImage i hi), hBCard i (hImage i hi)]
  · rw [hSCard, hTCard]
    exact (Nat.mul_le_mul hMany hk).trans_eq (by ring)

/-- A finite coloring of a balanced list admits a large monochromatic
balanced sublist. -/
theorem exists_openArmBalanced_subset_of_color {B : Type*} [Fintype B]
    (S : Finset J) (parent : J → I) (hS : OpenArmBalanced S parent) (color : J → B)
    (hB : 0 < Fintype.card B) :
    ∃ b : B, ∃ T ⊆ S, OpenArmBalanced T parent ∧
      (∀ j ∈ T, color j = b) ∧ S.card ≤ (4 * (Fintype.card B) ^ 2) * T.card := by
  classical
  let fibers (b : B) := S.filter fun j ↦ color j = b
  have hCount : S.card = ∑ b, (fibers b).card :=
    Finset.card_eq_sum_card_fiberwise (f := color) (fun _ _ ↦ Finset.mem_univ _)
  have hLarge : ∃ b, S.card ≤ Fintype.card B * (fibers b).card := by
    by_contra! hSmall
    let _ : Nonempty B := Fintype.card_pos_iff.mp hB
    have hStrict := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset B))
      Finset.univ_nonempty (fun b _ ↦ hSmall b)
    rw [← Finset.mul_sum, ← hCount, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id] at hStrict
    exact (Nat.lt_irrefl _) hStrict
  obtain ⟨b, hb⟩ := hLarge
  obtain ⟨T, hTF, hBal, hCard⟩ :=
    exists_openArmBalanced_subset_of_card_le parent hS (Finset.filter_subset _ _) hB hb
  exact ⟨b, T, hTF.trans (Finset.filter_subset _ _), hBal,
    fun j hj ↦ (Finset.mem_filter.mp (hTF hj)).2, hCard⟩

end BoseEinstein

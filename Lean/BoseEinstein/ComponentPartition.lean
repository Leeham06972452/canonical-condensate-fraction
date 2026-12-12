import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Positivity from a connected-component expansion

If the total activities of components containing a specified label are
small, the finite expansion is positive and its change on removing that
label is controlled. The comparison uses only smaller deletion ratios.
-/

namespace BoseEinstein

noncomputable section

variable {V : Type*} [DecidableEq V]

private theorem componentPartition_subset_le (W : Finset V → ℝ)
    (D T : Finset V) (hT : T ⊆ D)
    (hStep : ∀ F ⊆ D, ∀ i ∈ F, W (F.erase i) ≤ 2 * W F) :
    W T ≤ (2 : ℝ) ^ (D.card - T.card) * W D := by
  induction D using Finset.strongInductionOn
  rename_i D ih
  by_cases hEq : T = D
  · subst D
    simp
  · obtain ⟨i, hiD, hiT⟩ := Finset.ssubset_iff_exists_subset_erase.mp (lt_of_le_of_ne hT hEq)
    have hSub : D.erase i ⊆ D := Finset.erase_subset ..
    have hCard : D.card - T.card = ((D.erase i).card - T.card) + 1 := by
      have hc := Finset.card_le_card hiT
      have hD := Finset.card_erase_of_mem hiD
      have hD₀ : 0 < D.card := Finset.card_pos.mpr ⟨i, hiD⟩
      omega
    rw [hCard, pow_succ]
    calc
      _ ≤ (2 : ℝ) ^ ((D.erase i).card - T.card) * W (D.erase i) :=
        ih (D.erase i) (Finset.erase_ssubset hiD) hiT (fun F hF j hj ↦ hStep F (hF.trans hSub) j hj)
      _ ≤ (2 : ℝ) ^ ((D.erase i).card - T.card) * (2 * W D) :=
        mul_le_mul_of_nonneg_left (hStep D subset_rfl i hiD) (by positivity)
      _ = _ := by ring

/-- Subsets representing a component containing the distinguished vertex. -/
def componentSupports (D : Finset V) (i : V) : Finset (Finset V) :=
  D.powerset.filter (fun S ↦ i ∈ S ∧ 2 ≤ S.card)

set_option maxHeartbeats 500000 in
/-- A small sum of connected activities gives positivity and a deletion
ratio in the closed interval from one half to three halves. -/
theorem componentPartition_pos_and_deletion_bound (W w : Finset V → ℝ)
    (hEmpty : W ∅ = 1)
    (hRecur : ∀ D i, i ∈ D →
      W D - W (D.erase i) = ∑ S ∈ componentSupports D i, w S * W (D \ S))
    (hSmall : ∀ D i, i ∈ D →
      (∑ S ∈ componentSupports D i, |w S| * (2 : ℝ) ^ (S.card - 1)) ≤ 1 / 2)
    (D : Finset V) :
    0 < W D ∧ ∀ i ∈ D, |W D - W (D.erase i)| ≤ W (D.erase i) / 2 := by
  induction D using Finset.strongInductionOn
  rename_i D ih
  have hRatio (i : V) (hi : i ∈ D) : |W D - W (D.erase i)| ≤ W (D.erase i) / 2 := by
    let T := D.erase i
    have hT : T ⊂ D := Finset.erase_ssubset hi
    have hWT : 0 < W T := (ih T hT).1
    have hStep (F : Finset V) (hF : F ⊆ T) (j : V) (hj : j ∈ F) :
        W (F.erase j) ≤ 2 * W F := by
      have h := ((ih F (lt_of_le_of_lt hF hT)).2 j hj)
      linarith [(abs_le.mp h).1]
    have hPoint (S : Finset V) (hS : S ∈ componentSupports D i) :
        |w S * W (D \ S)| ≤ |w S| * (2 : ℝ) ^ (S.card - 1) * W T := by
      simp only [componentSupports, Finset.mem_filter, Finset.mem_powerset] at hS
      have hST : D \ S ⊆ T := by
        intro j hj
        obtain ⟨hjD, hjS⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_erase.mpr ⟨fun h ↦ hjS (h.symm ▸ hS.2.1), hjD⟩
      have hCard : T.card - (D \ S).card = S.card - 1 := by
        have hDC := Finset.card_le_card hS.1
        dsimp only [T]
        rw [Finset.card_erase_of_mem hi, Finset.card_sdiff_of_subset hS.1]
        omega
      have hCost := componentPartition_subset_le W T (D \ S) hST hStep
      have hPos : 0 < W (D \ S) := (ih _ (lt_of_le_of_lt hST hT)).1
      rw [abs_mul, abs_of_pos hPos, mul_assoc]
      rw [hCard] at hCost
      exact mul_le_mul_of_nonneg_left hCost (abs_nonneg _)
    rw [hRecur D i hi]
    calc
      _ ≤ ∑ S ∈ componentSupports D i, |w S * W (D \ S)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ componentSupports D i, |w S| * (2 : ℝ) ^ (S.card - 1) * W T :=
        Finset.sum_le_sum hPoint
      _ ≤ _ := by
        rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm (W T)]
        exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hSmall D i hi) hWT.le
  refine ⟨?_, hRatio⟩
  rcases D.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, hEmpty]
    norm_num
  · have hPos := (ih (D.erase i) (Finset.erase_ssubset hi)).1
    linarith [(abs_le.mp (hRatio i hi)).1]

end
end BoseEinstein

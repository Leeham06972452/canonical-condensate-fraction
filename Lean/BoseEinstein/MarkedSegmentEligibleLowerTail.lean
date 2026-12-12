import BoseEinstein.MarkedSegmentCycleBlockPacking

/-! Exponential lower tail for eligible marks on indicated long-cycle vertices. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- At small mark intensity the eligible count on any indicated set of
long-cycle vertices is at least a constant fraction of its independent
marking mean, with an exponential lower-tail bound. -/
theorem markLaw_real_eligibleCenters_lowerTail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm ι) (P : ℕ) (C : Finset ι)
    (hαP : 4 * (P : ℝ) * (α : ℝ) ≤ 1 / 2)
    (hLong : ∀ x ∈ C, ∀ k : ℕ, 0 < k → k ≤ P → (σ ^ k) x ≠ x)
    {m : ℝ} (hm : m ≤ (α : ℝ) * C.card) :
    (markLaw α).real {marks | ((eligibleCenters σ P C marks).card : ℝ) ≤ m / 20} ≤
      Real.exp (-m / 80) := by
  classical
  obtain ⟨S, I, hI, hDis, hCov⟩ := exists_disjoint_cycleBlockPacking σ P C
  let B (a : S) := cycleBlock σ (2 * P) a.val
  let D (a : S) := I a.val
  have hDC (a : S) : D a ⊆ C := (hI a a.property).2.trans Finset.inter_subset_right
  have hDB (a : S) : D a ⊆ B a :=
    (hI a a.property).2.trans (Finset.inter_subset_left.trans (cycleBlock_mono σ (by omega) a.val))
  have hDis' : Pairwise (fun (a b : S) ↦ Disjoint (B a) (B b)) := fun a b hab ↦
    hDis a.property b.property (fun h ↦ hab (Subtype.ext h))
  have hWindow (a : S) (x : ι) (hx : x ∈ D a) (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ P) :=
    cycleBlock_exclusion_window σ P ((Finset.mem_inter.mp ((hI a a.property).2 hx)).1)
      hk₀ hk (hLong x (hDC a hx) k hk₀ hk)
  have hProb (a : S) : 1 / 2 ≤ (1 - (α : ℝ)) ^ ((B a).card - 1) := by
    have hSize : (B a).card - 1 ≤ 4 * P := by
      have h := cycleBlock_card_le σ (2 * P) a.val
      dsimp only [B]
      omega
    have hSize' : ((B a).card - 1 : ℕ) ≤ 4 * (P : ℝ) := by exact_mod_cast hSize
    have hLinear := mul_le_mul_of_nonneg_right hSize' α.property.1
    have hBern := one_add_mul_le_pow (a := -(α : ℝ)) (by linarith [α.property.2]) ((B a).card - 1)
    rw [← sub_eq_add_neg] at hBern
    exact (show (1 / 2 : ℝ) ≤ 1 + (↑((B a).card - 1) : ℝ) * -(α : ℝ) by linarith).trans hBern
  have hCov' : (C.card : ℝ) ≤ 5 * ∑ a : S, ((D a).card : ℝ) := by
    dsimp only [D]
    rw [Finset.sum_coe_sort (f := fun a ↦ ((I a).card : ℝ))]
    exact_mod_cast hCov
  have hMean : m / 10 ≤ ∑ a : S, (D a).card * ((α : ℝ) * (1 - (α : ℝ)) ^ ((B a).card - 1)) := calc
    m / 10 ≤ (α : ℝ) * (∑ a : S, ((D a).card : ℝ)) / 2 := by
      have := mul_le_mul_of_nonneg_left hCov' α.property.1
      linarith
    _ = ∑ a : S, (D a).card * ((α : ℝ) * (1 / 2)) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun a _ ↦
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hProb a) α.property.1) (Nat.cast_nonneg _))
  convert markLaw_real_eligibleCenters_le_of_blocks α σ P C B D hDB hDC hDis' hWindow hMean
    (show m / 20 ≤ m / 10 / 2 by ring_nf; rfl) using 1
  congr 1
  ring

end
end BoseEinstein.MarkedSegment

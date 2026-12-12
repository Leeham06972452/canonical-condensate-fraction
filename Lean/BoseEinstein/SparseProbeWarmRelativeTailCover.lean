import BoseEinstein.SparseProbeWarmQuarterRelativeRoots
import BoseEinstein.LocalNumberTail

/-! Charge the relative anchor-cell occupancy tails to disjoint physical
fine-cell covers with explicit overlap multiplicity. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical

noncomputable section

private theorem sparseProbe_localNumber_mono {X P : Type*} [Fintype P]
    {D E : Set X} (h : D ⊆ E) (z : P → X) : localNumber D z ≤ localNumber E z := by
  apply Finset.card_le_card
  intro r hr
  rw [mem_localCellLabels] at hr ⊢
  exact h hr

private theorem sparseProbe_numberTail_mono {M : ℕ} : Monotone (numberTail M) := by
  intro a b h
  by_cases ha : M < a
  · simp only [numberTail, ha, ha.trans_le h, ite_true]
    exact_mod_cast h
  · simp only [numberTail, ha, ite_false]
    positivity

/-- The total number-tail loss is at most twice the fine-cell multiple
occupation budget, with every fine cell charged at most its cover multiplicity. -/
theorem sparseProbe_exchangeNumberTailMean_le_refinement_cover {X P I J : Type*}
    [MeasurableSpace X] [Fintype P] [Fintype I] [Fintype J] (ν : Measure (P → X)) [IsFiniteMeasure ν]
    (unit : I → Set X) (fine : J → Set X) (cover : I → Finset J)
    (hUnit : ∀ i, MeasurableSet (unit i)) (hFine : ∀ j, MeasurableSet (fine j))
    (hDisj : Pairwise (fun j j' ↦ Disjoint (fine j) (fine j')))
    (hCover : ∀ i, unit i ⊆ ⋃ j ∈ cover i, fine j) {M overlap : ℕ}
    (hCard : ∀ i, 2 * (cover i).card ≤ M)
    (hOverlap : ∀ j, (Finset.univ.filter (fun i ↦ j ∈ cover i)).card ≤ overlap) :
    exchangeNumberTailMean ν unit M ≤
      2 * (overlap : ℝ) * ∑ j, ∫ z, (localMultipleCount (fine j) z : ℝ) ∂ν := by
  let G (j : J) := ∫ z, (localMultipleCount (fine j) z : ℝ) ∂ν
  have hG (j : J) : 0 ≤ G j := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hLocal (i : I) : (∫ z, numberTail M (localNumber (unit i) z) ∂ν) ≤ 2 * ∑ j ∈ cover i, G j := by
    let D (j : cover i) := fine j.val
    have hD : Pairwise (fun a b : cover i ↦ Disjoint (D a) (D b)) := fun a b hab ↦ hDisj (fun h ↦ hab (Subtype.ext h))
    have hSub : unit i ⊆ ⋃ j, D j := by simpa only [D, iUnion_subtype] using hCover i
    have hIntegrable (E : Set X) (hE : MeasurableSet E) : Integrable (fun z : P → X ↦ numberTail M (localNumber E z)) ν := by
      apply Integrable.of_bound ((measurable_numberTail M).comp (measurable_localNumber hE)).aestronglyMeasurable (Fintype.card P)
      exact Eventually.of_forall fun z ↦ by
        change ‖numberTail M (localNumber E z)‖ ≤ _
        rw [Real.norm_of_nonneg (numberTail_nonneg _ _)]
        exact (numberTail_le_coe _ _).trans (by exact_mod_cast localNumber_le_card E z)
    have hMono := integral_mono (hIntegrable _ (hUnit i)) (hIntegrable _ (MeasurableSet.iUnion fun j : cover i ↦ hFine j.val))
      (fun z ↦ sparseProbe_numberTail_mono (sparseProbe_localNumber_mono hSub z))
    have hBound := integral_numberTail_localNumber_le_two_mul_sum_multiple D (fun j ↦ hFine j.val) hD
      (w := fun _ ↦ (1 : ℝ)) (integrable_const (μ := ν) 1) (Eventually.of_forall (fun _ ↦ zero_le_one))
      (by simpa only [Fintype.card_coe] using hCard i)
    rw [← Finset.sum_coe_sort]
    exact hMono.trans (by simpa only [G, D, mul_one] using hBound)
  have hSum : (∑ i, ∑ j ∈ cover i, G j) =
      ∑ j, ((Finset.univ.filter (fun i ↦ j ∈ cover i)).card : ℝ) * G j := by
    calc
      _ = ∑ i, ∑ j : J, if j ∈ cover i then G j else 0 := by simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold exchangeNumberTailMean
  refine (Finset.sum_le_sum (fun i _ ↦ hLocal i)).trans ?_
  rw [← Finset.mul_sum, hSum, mul_assoc]
  gcongr 1
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap j) (hG j)

end
end BoseEinstein

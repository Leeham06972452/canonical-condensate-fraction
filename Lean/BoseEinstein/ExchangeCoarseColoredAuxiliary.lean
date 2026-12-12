import BoseEinstein.ExchangeCoarseAuxiliaryColor

/-! # Assemble the actual auxiliary trials over the separated colors -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- A trial constructed on each separated color gives an actual trial for
every cell in the original list. The plateau identity adds exactly and
the enlarged neighborhood is the original full neighborhood. -/
theorem exists_exchangeCoarseMesh_auxiliary_of_separated
    {L H : SideLength} {m n : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (μ : Measure (ι → Torus L)) [IsProbabilityMeasure μ] (hn : 0 < n)
    {v : Interaction} (count expense : Child m → FockSpectralTrial H v → ℝ)
    {u K E D : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (hWidth : K ≤ torusMeshWidth L m)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (cells : Finset (Child m)) (hCells : cells.Nonempty) :
    let mult (a : Finset (Child m)) := ∑ i ∈ exchangeCoarseMeshRefinement hn a,
      ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ
    let population (a : Finset (Child m)) := ∫ X,
      (localNumber (exchangeCoarseMeshEnlarged L a K) X : ℝ) ∂μ
    (∀ a : Finset (Child m), a ⊆ cells → a.Nonempty →
      (∀ i ∈ a, ∀ j ∈ a, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) →
      ∃ aux : Child m → FockSpectralTrial H v,
        (∀ i ∈ a, Summable (aux i).weightedSectorEnergy) ∧
        mult a = ∑ i ∈ a, count i (aux i) ∧
        (∑ i ∈ a, expense i (aux i)) ≤ D * (E + (a.card : ℝ) * K + u * population a)) →
    ∃ aux : Child m → FockSpectralTrial H v,
      (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
      mult cells = (∑ i ∈ cells, count i (aux i)) ∧
      (∑ i ∈ cells, expense i (aux i)) ≤
        ((27 ^ 3 * (27 ^ 3 - 1) + 1 : ℕ) : ℝ) * D * (E + (cells.card : ℝ) * K + u * population cells) := by
  intro mult population hSeparated
  obtain ⟨color, hColor⟩ := exists_exchangeCoarseAuxiliaryColoring L cells hWidth
  let group := fun c ↦ cells.filter (fun i ↦ color i = c)
  have hSub (c) : group c ⊆ cells := Finset.filter_subset _ _
  have hDisjoint (c) : ∀ i ∈ group c, ∀ j ∈ group c, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K) := by
    intro i hi j hj hij
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact hColor i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm)
  obtain ⟨i₀, hi₀⟩ := hCells
  have hNonempty : (group (color i₀)).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, rfl⟩⟩
  obtain ⟨defaultTrial, _⟩ := hSeparated (group (color i₀)) (hSub _) hNonempty (hDisjoint _)
  have hTrial (c) : ∃ aux : Child m → FockSpectralTrial H v,
      (∀ i ∈ group c, Summable (aux i).weightedSectorEnergy) ∧
      mult (group c) = ∑ i ∈ group c, count i (aux i) ∧
      (∑ i ∈ group c, expense i (aux i)) ≤ D * (E + ((group c).card : ℝ) * K + u * population (group c)) := by
    by_cases h : (group c).Nonempty
    · exact hSeparated (group c) (hSub c) h (hDisjoint c)
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨defaultTrial, ?_⟩
      simp only [hEmpty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty, Finset.card_empty,
        Nat.cast_zero, zero_mul, add_zero, true_and]
      have hMass : 0 ≤ population ∅ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
      exact ⟨by simp [mult, exchangeCoarseMeshRefinement], by positivity⟩
  choose aux hEnergy hCount hExpense using hTrial
  let glued (i : Child m) := aux (color i) i
  have hFineSum : (∑ c, mult (group c)) = mult cells := by
    let test (i : Child (m * n)) := ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ
    have hFilter (c) : (exchangeCoarseMeshRefinement hn cells).filter
        (fun i ↦ color (shiftedMeshParent hn i) = c) = exchangeCoarseMeshRefinement hn (group c) := by
      ext i
      simp only [exchangeCoarseMeshRefinement, group, Finset.mem_filter, Finset.mem_univ, true_and]
    have hSum := Finset.sum_fiberwise (exchangeCoarseMeshRefinement hn cells)
      (fun i ↦ color (shiftedMeshParent hn i)) test
    simp_rw [hFilter] at hSum
    exact hSum
  have hReduce (stat : Child m → FockSpectralTrial H v → ℝ) :
      (∑ c, ∑ i ∈ group c, stat i (aux c i)) = ∑ i ∈ cells, stat i (glued i) := by
    rw [← Finset.sum_fiberwise cells color (fun i ↦ stat i (glued i))]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    unfold glued
    rw [(Finset.mem_filter.mp hi).2]
  refine ⟨glued, fun i hi ↦ hEnergy (color i) i (Finset.mem_filter.mpr ⟨hi, rfl⟩), ?_, ?_⟩
  · rw [← hFineSum, ← hReduce count]
    exact Finset.sum_congr rfl (fun c _ ↦ hCount c)
  · rw [← hReduce expense]
    have hBound (c) : (∑ i ∈ group c, expense i (aux c i)) ≤
        D * (E + (cells.card : ℝ) * K + u * population cells) := by
      have hDom : exchangeCoarseMeshEnlarged L (group c) K ⊆ exchangeCoarseMeshEnlarged L cells K := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨i, hSub c hi, hxi⟩
      have hMass : population (group c) ≤ population cells := by
        simpa only [mul_one] using exchange_integral_localNumber_mono
          (measurableSet_exchangeCoarseMeshEnlarged L (group c) K)
          (measurableSet_exchangeCoarseMeshEnlarged L cells K) hDom
          (integrable_const (μ := μ) (1 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      have hCard : ((group c).card : ℝ) ≤ cells.card := by exact_mod_cast Finset.card_le_card (hSub c)
      refine (hExpense c).trans (mul_le_mul_of_nonneg_left ?_ hD)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCard hK))
        (mul_le_mul_of_nonneg_left hMass hu)
    exact (Finset.sum_le_sum fun c _ ↦ hBound c).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc])

end
end BoseEinstein

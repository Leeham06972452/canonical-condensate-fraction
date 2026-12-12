import BoseEinstein.SparseProbeWarmBoundedQuarterRelativeSelection
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! Transfer a fine-mesh multiple count to disjoint relative anchor cells. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped Classical
open private staticProbeCenteredDisplacement from BoseEinstein.StaticProbeRootCenteredGeometry
open private sparseProbeCenteredDisplacement_abs_eq_coordinateDist from BoseEinstein.SparseProbeWarmUnitAnchorCover

noncomputable section

private theorem sum_localMultipleCount_inter_le {X ι C : Type*} [Fintype ι] [Fintype C]
    (unit : C → Set X) (hUnit : Pairwise (fun i j ↦ Disjoint (unit i) (unit j)))
    (fine : Set X) (p : ι → X) :
    (∑ c, localMultipleCount (unit c ∩ fine) p) ≤ localMultipleCount fine p := by
  let labels (c : C) := localCellLabels (unit c ∩ fine) p
  have hSub (c : C) : labels c ⊆ localCellLabels fine p := fun i hi ↦
    (mem_localCellLabels fine p i).mpr ((mem_localCellLabels (unit c ∩ fine) p i).mp hi).2
  by_cases hf : 2 ≤ (localCellLabels fine p).card
  · rw [localMultipleCount, ite_eq_left hf]
    have hCount : (∑ c, localMultipleCount (unit c ∩ fine) p) ≤ ∑ c, (labels c).card := by
      apply Finset.sum_le_sum
      intro c _
      unfold localMultipleCount
      split <;> simp [labels]
    refine hCount.trans ?_
    have hDisj := pairwise_disjoint_localCellLabels (fun c ↦ unit c ∩ fine)
      (fun i j hij ↦ (hUnit hij).mono Set.inter_subset_left Set.inter_subset_left) p
    rw [← Finset.card_biUnion (fun c _ d _ hcd ↦ hDisj hcd)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ ↦ hSub c)
  · rw [localMultipleCount, ite_eq_right hf, Finset.sum_eq_zero]
    intro c _
    exact ite_eq_right fun hc ↦ hf (hc.trans (Finset.card_le_card (hSub c)))

set_option maxHeartbeats 2000000 in
/-- Unit cells need no common mesh alignment with the fine cubes. Intersect
each unit cell with the fine partition, and charge the intersections to
the physical fine cube only once across all disjoint unit cells. -/
theorem exchangeNumberTailMean_le_two_multiple_of_intersections
    {X ι C D : Type*} [MeasurableSpace X] [Fintype ι] [LinearOrder ι] [Fintype C] [Fintype D]
    (μ : Measure (ι → X)) [IsFiniteMeasure μ] (unit : C → Set X) (fine : D → Set X)
    (hUnit : Pairwise (fun i j ↦ Disjoint (unit i) (unit j)))
    (hFine : Pairwise (fun i j ↦ Disjoint (fine i) (fine j)))
    (hUnitMeas : ∀ c, MeasurableSet (unit c)) (hFineMeas : ∀ d, MeasurableSet (fine d))
    (hCover : ∀ c, unit c ⊆ ⋃ d, fine d) {M : ℕ}
    (hCard : ∀ c, 2 * (Finset.univ.filter fun d ↦ (unit c ∩ fine d).Nonempty).card ≤ M) :
    exchangeNumberTailMean μ unit M ≤ 2 * ∑ d, ∫ p, (localMultipleCount (fine d) p : ℝ) ∂μ := by
  let f (c : C) (d : D) := unit c ∩ fine d
  let hit (c : C) := Finset.univ.filter fun d ↦ (f c d).Nonempty
  have hInt {B : Set X} (hB : MeasurableSet B) : Integrable (fun p : ι → X ↦ (localMultipleCount B p : ℝ)) μ := by
    apply Integrable.of_bound (measurable_localMultipleCount_real hB).aestronglyMeasurable (Fintype.card ι)
    filter_upwards with p
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      (show (localMultipleCount B p : ℝ) ≤ Fintype.card ι by
        exact_mod_cast (localMultipleCount_le_localNumber B p).trans (localNumber_le_card B p))
  have hOne (c : C) : (∫ p, numberTail M (localNumber (unit c) p) ∂μ) ≤
      2 * ∑ d, ∫ p, (localMultipleCount (f c d) p : ℝ) ∂μ := by
    let Q (d : hit c) := f c d.val
    have hPair : Pairwise (fun d e : hit c ↦ Disjoint (Q d) (Q e)) := fun d e hne ↦
      (hFine (fun heq ↦ hne (Subtype.ext heq))).mono Set.inter_subset_right Set.inter_subset_right
    have hUnion : (⋃ d : hit c, Q d) = unit c := by
      ext x
      constructor
      · intro hx
        obtain ⟨d, hd⟩ := mem_iUnion.mp hx
        exact hd.1
      · intro hx
        obtain ⟨d, hd⟩ := mem_iUnion.mp (hCover c hx)
        exact mem_iUnion.mpr ⟨⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hd⟩⟩⟩, hx, hd⟩
    have hCap : 2 * Fintype.card (hit c) ≤ M := by rw [Fintype.card_coe]; exact hCard c
    have h := integral_numberTail_localNumber_le_two_mul_sum_multiple Q
      (fun d ↦ (hUnitMeas c).inter (hFineMeas d.val)) hPair
      (w := fun _ ↦ (1 : ℝ)) (integrable_const (μ := μ) 1)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hCap
    simp only [hUnion, mul_one, Q] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Finset.sum_coe_sort (hit c) (fun d ↦ ∫ p, (localMultipleCount (f c d) p : ℝ) ∂μ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hTwo (d : D) : (∑ c, ∫ p, (localMultipleCount (f c d) p : ℝ) ∂μ) ≤
      ∫ p, (localMultipleCount (fine d) p : ℝ) ∂μ := by
    rw [← integral_finsetSum _ (fun c _ ↦ hInt ((hUnitMeas c).inter (hFineMeas d)))]
    refine integral_mono (integrable_finsetSum _ fun c _ ↦ hInt ((hUnitMeas c).inter (hFineMeas d))) (hInt (hFineMeas d)) ?_
    intro p
    change (∑ c, (localMultipleCount (unit c ∩ fine d) p : ℝ)) ≤ (localMultipleCount (fine d) p : ℝ)
    exact_mod_cast sum_localMultipleCount_inter_le unit hUnit (fine d) p
  unfold exchangeNumberTailMean
  calc
    _ ≤ ∑ c, 2 * ∑ d, ∫ p, (localMultipleCount (f c d) p : ℝ) ∂μ := Finset.sum_le_sum fun c _ ↦ hOne c
    _ = 2 * ∑ d, ∑ c, ∫ p, (localMultipleCount (f c d) p : ℝ) ∂μ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hTwo d) (by norm_num)

/-- The final relative unit cell can extend beyond the triple cube by less
than two units. The same bound holds across the periodic seam. -/
theorem sparseProbeRelativeAnchorCell_coordinateDist_le (L : SideLength) {H : ℝ} (hH : 0 ≤ H)
    (origin : Fin 3 → ℝ) (c : SparseProbeAnchorOffset H) {x : Torus L}
    (hx : x ∈ sparseProbeRelativeAnchorCell L H origin c) (l : Fin 3) :
    dist (localTorusPositionProject L origin l) (x l) ≤ 3 * H / 2 + 2 := by
  rw [← sparseProbeCenteredDisplacement_abs_eq_coordinateDist]
  have hLow : 0 ≤ ((c l).val : ℝ) := Nat.cast_nonneg _
  have hHigh : ((c l).val : ℝ) ≤ (⌈3 * H⌉₊ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (c l).isLt
  have hCeil := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hH)
  rcases hx l with ⟨hLeft, hRight⟩
  exact abs_le.mpr ⟨by linarith only [hLeft, hLow], by linarith only [hRight, hHigh, hCeil]⟩

/-- Coarse charts separated in at least one circle coordinate have a
disjoint family of relative unit cells, including their final cells. -/
theorem pairwise_disjoint_sparseProbeRelativeAnchorCells_of_separation (L : SideLength) {H : ℝ} (hH : 0 ≤ H)
    {I : Type*} (origin : I → Fin 3 → ℝ)
    (hSep : Pairwise fun i j ↦ ∃ l : Fin 3,
      3 * H + 4 < dist (localTorusPositionProject L (origin i) l) (localTorusPositionProject L (origin j) l)) :
    Pairwise fun i j : I × SparseProbeAnchorOffset H ↦ Disjoint
      (sparseProbeRelativeAnchorCell L H (origin i.1) i.2) (sparseProbeRelativeAnchorCell L H (origin j.1) j.2) := by
  rintro ⟨i, c⟩ ⟨j, d⟩ hne
  by_cases heq : i = j
  · subst j
    exact pairwise_disjoint_sparseProbeRelativeAnchorCell L H (origin i) (fun h ↦ hne (Prod.ext rfl h))
  · obtain ⟨l, hl⟩ := hSep heq
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h₁ := sparseProbeRelativeAnchorCell_coordinateDist_le L hH (origin i) c hx l
    have h₂ := sparseProbeRelativeAnchorCell_coordinateDist_le L hH (origin j) d hx' l
    rw [dist_comm] at h₂
    have h := (dist_triangle (localTorusPositionProject L (origin i) l) (x l)
      (localTorusPositionProject L (origin j) l)).trans (add_le_add h₁ h₂)
    linarith only [h, hl]

end
end BoseEinstein

import BoseEinstein.SparseProbeWarmQuarterOccupancyReadout

/-! A physical refinement reduces both anchor exclusions to fine-cell counts. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical

noncomputable section

/-- The selected unit cells as a finite subset of the actual anchor mesh. -/
def sparseProbeWarmAnchorCellFinset (L : SideLength) {m n : ℕ} (coarse : Finset (Child m)) : Finset (Child n) :=
  Finset.univ.filter fun i ↦ ∃ q ∈ coarse, (torusMeshCell L i ∩ sparseProbeGuard L q).Nonempty

set_option maxHeartbeats 1900000 in
/-- Uniformly refine each physical anchor cell. Once the count cap exceeds
twice the number of possible subcells, the tail cost is at most twice the
multiple count on that one refinement. -/
theorem sparseProbeWarm_exchangeNumberTailMean_le_refinement {L : SideLength} {m n sub : ℕ}
    (hn : 0 < n) (hsub : 0 < sub) (coarse : Finset (Child m)) {ι : Type*} [Fintype ι]
    (ν : Measure (ι → Torus L)) [IsFiniteMeasure ν] {M : ℕ} (hM : 2 * sub ^ 3 ≤ M) :
    let unit (i : sparseProbeWarmAnchorCells L (n := n) coarse) := torusMeshCell L i.val
    let U := sparseProbeWarmAnchorCellFinset L (n := n) coarse
    exchangeNumberTailMean ν unit M ≤
      2 * ∑ j ∈ exchangeCoarseMeshRefinement hsub U, ∫ X, (localMultipleCount (torusMeshCell L j) X : ℝ) ∂ν := by
  intro unit U
  let H (j : Child (n * sub)) := ∫ X, (localMultipleCount (torusMeshCell L j) X : ℝ) ∂ν
  let B (i : Child n) := exchangeCoarseMeshRefinement hsub {i}
  let W (i : Child n) := ∫ X, numberTail M (localNumber (torusMeshCell L i) X) ∂ν
  have hLocal (i : Child n) : W i ≤ 2 * ∑ j ∈ B i, H j := by
    let Q (j : B i) := torusMeshCell L j.val
    have hCover : (⋃ j : B i, Q j) = torusMeshCell L i := by
      rw [show (⋃ j : B i, Q j) = exchangeCoarseMeshRegion L (B i) by ext x; simp [Q, exchangeCoarseMeshRegion],
        show B i = exchangeCoarseMeshRefinement hsub {i} from rfl, exchangeCoarseMeshRefinement_region L hn hsub]
      simp [exchangeCoarseMeshRegion]
    have hNe : Pairwise (fun x y : B i ↦ Disjoint (Q x) (Q y)) :=
      fun x y hxy ↦ pairwise_disjoint_torusMeshCell L (Nat.mul_pos hn hsub) (fun hv ↦ hxy (Subtype.ext hv))
    have hCard : (B i).card ≤ sub ^ 3 := by
      simpa only [Finset.card_singleton, one_mul] using
        card_exchangeCoarseMeshRefinement_le hsub ({i} : Finset (Child n))
    have hCap : 2 * Fintype.card (B i) ≤ M := by
      rw [Fintype.card_coe]
      exact (Nat.mul_le_mul_left 2 hCard).trans hM
    have h := integral_numberTail_localNumber_le_two_mul_sum_multiple Q
      (fun j ↦ measurableSet_torusMeshCell L j.val) hNe
      (w := fun _ ↦ (1 : ℝ)) (integrable_const (μ := ν) 1) (Eventually.of_forall (fun _ ↦ zero_le_one)) hCap
    rw [← Finset.sum_coe_sort]
    simpa only [hCover, mul_one, H, Q, W] using h
  have hSum : (∑ i ∈ U, ∑ j ∈ B i, H j) = ∑ j ∈ exchangeCoarseMeshRefinement hsub U, H j := by
    have hFiber (i : Child n) (hi : i ∈ U) :
        (exchangeCoarseMeshRefinement hsub U).filter (fun j ↦ shiftedMeshParent hsub j = i) = B i := by
      ext j
      simp only [exchangeCoarseMeshRefinement, B, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact ⟨And.right, fun hj ↦ ⟨hj ▸ hi, hj⟩⟩
    calc
      _ = ∑ i ∈ U, ∑ j ∈ (exchangeCoarseMeshRefinement hsub U).filter
          (fun j ↦ shiftedMeshParent hsub j = i), H j := Finset.sum_congr rfl (fun i hi ↦ by rw [hFiber i hi])
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun j hj ↦ (Finset.mem_filter.mp hj).2) H
  have hU : (∑ i : sparseProbeWarmAnchorCells L (n := n) coarse, W i.val) = ∑ i ∈ U, W i := by
    let hIndex : sparseProbeWarmAnchorCells L (n := n) coarse ≃ U :=
      Equiv.subtypeEquivRight fun i ↦ by simp [U, sparseProbeWarmAnchorCellFinset]
    calc
      _ = ∑ i : sparseProbeWarmAnchorCells L (n := n) coarse, W (hIndex i).val := rfl
      _ = ∑ i : U, W i.val := Equiv.sum_comp hIndex (fun i : U ↦ W i.val)
      _ = _ := Finset.sum_coe_sort _ _
  rw [exchangeNumberTailMean, show (fun i : sparseProbeWarmAnchorCells L (n := n) coarse ↦
    ∫ X, numberTail M (localNumber (unit i) X) ∂ν) = (fun i ↦ W i.val) from rfl, hU]
  exact (Finset.sum_le_sum (fun i _ ↦ hLocal i)).trans (by rw [← Finset.mul_sum, hSum])

/-- Two fine-cell budgets suffice for the complete two-anchor occupancy
loss. The unit-mesh budget uses its honest subdivision, and the close-pair
budget uses the half-shifted fine cells near the same coarse family. -/
theorem sparseProbeWarm_occupancyBudget_of_fineCounts {L : SideLength} {m n sub fine : ℕ}
    (hn : 0 < n) (hsub : 0 < sub) (coarse : Finset (Child m)) {ι : Type*} [Fintype ι]
    (ν : Measure (ι → Torus L)) [IsFiniteMeasure ν] {M : ℕ} (hM : 2 * sub ^ 3 ≤ M) {δ V : ℝ} :
    let unit (i : sparseProbeWarmAnchorCells L (n := n) coarse) := torusMeshCell L i.val
    let U := sparseProbeWarmAnchorCellFinset L (n := n) coarse
    let F (i : sparseProbeWarmFineAnchorCells L (n := fine) coarse) := halfShiftedTorusMeshCell L i.val.1 i.val.2
    (∑ j ∈ exchangeCoarseMeshRefinement hsub U, ∫ X, (localMultipleCount (torusMeshCell L j) X : ℝ) ∂ν) ≤
      δ / 36 * V →
    (∑ i, ∫ X, (localMultipleCount (F i) X : ℝ) ∂ν) ≤ δ / 36 * V →
    2 * (exchangeNumberTailMean ν unit M + ∑ i, ∫ X, (localMultipleCount (F i) X : ℝ) ∂ν) ≤ δ / 6 * V := by
  intro unit U F hTail hGap
  have hBound := sparseProbeWarm_exchangeNumberTailMean_le_refinement hn hsub coarse ν hM
  change exchangeNumberTailMean ν unit M ≤
    2 * ∑ j ∈ exchangeCoarseMeshRefinement hsub U, ∫ X, (localMultipleCount (torusMeshCell L j) X : ℝ) ∂ν at hBound
  linarith only [hBound, hTail, hGap]

end
end BoseEinstein

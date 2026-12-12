import BoseEinstein.SparseProbeWarmRelativeOccupancyTransfer
import BoseEinstein.SparseProbeWarmRelativeFineGeometry

/-! Bound the retained anchor's unit-cell number tails by the physical fine mesh. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical

noncomputable section

/-- A fixed positive minimum fine width gives a uniform occupancy cutoff
for every relative chart. The multiple count is taken on the selected
physical mesh patch covering those charts. -/
theorem exists_sparseProbeWarmRelative_numberTail_le_physicalMesh {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M₀ : ℕ, ∀ (L : SideLength) {n : ℕ} (_hn : 0 < n), r₀ ≤ torusMeshWidth L n →
    ∀ {I ι : Type*} [Fintype I] [Fintype ι] [LinearOrder ι]
      (μ : Measure (ι → Torus L)) [IsFiniteMeasure μ] (origin : I → Fin 3 → ℝ) {H : ℝ}, 0 ≤ H →
    (Pairwise fun i j ↦ ∃ l : Fin 3, 3 * H + 4 <
      dist (localTorusPositionProject L (origin i) l) (localTorusPositionProject L (origin j) l)) →
    ∀ (mesh : Finset (Child n)),
    (∀ i c x, x ∈ sparseProbeRelativeAnchorCell L H (origin i) c → ∃ q ∈ mesh, x ∈ torusMeshCell L q) →
    ∀ M ≥ M₀,
      exchangeNumberTailMean μ
        (fun h : I × SparseProbeAnchorOffset H ↦ sparseProbeRelativeAnchorCell L H (origin h.1) h.2) M ≤
      2 * ∑ q ∈ mesh, ∫ p, (localMultipleCount (torusMeshCell L q) p : ℝ) ∂μ := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * (2 + r₀⁻¹) ^ 3)
  refine ⟨M₀, ?_⟩
  intro L n hn hWidth I ι _ _ _ μ _ origin H hH hSep mesh hCover M hM
  let U (h : I × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell L H (origin h.1) h.2
  let F (q : mesh) := torusMeshCell L q.val
  have hFine : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := fun i j hne ↦
    pairwise_disjoint_torusMeshCell L hn (fun heq ↦ hne (Subtype.ext heq))
  have hUnion (h : I × SparseProbeAnchorOffset H) : U h ⊆ ⋃ q, F q := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := hCover h.1 h.2 x hx
    exact mem_iUnion.mpr ⟨(⟨q, hq⟩ : mesh), hqx⟩
  have hCard (h : I × SparseProbeAnchorOffset H) :
      2 * (Finset.univ.filter fun q : mesh ↦ (U h ∩ F q).Nonempty).card ≤ M := by
    let hit : Finset mesh := Finset.univ.filter fun q ↦ (U h ∩ F q).Nonempty
    let hitFull : Finset (Child n) := Finset.univ.filter fun q ↦ (U h ∩ torusMeshCell L q).Nonempty
    have hSub : hit.map (Function.Embedding.subtype _) ⊆ hitFull := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have hHit := Finset.card_le_card hSub
    rw [Finset.card_map] at hHit
    have hWidthCount : (hitFull.card : ℝ) ≤ (2 + r₀⁻¹) ^ 3 :=
      card_sparseProbeRelativeAnchorCell_inter_torusMeshCell_le L hn hr₀ hWidth H (origin h.1) h.2
    have hHitReal : (hit.card : ℝ) ≤ hitFull.card := by exact_mod_cast hHit
    have hBound := mul_le_mul_of_nonneg_left (hHitReal.trans hWidthCount) (by norm_num : (0 : ℝ) ≤ 2)
    exact (show 2 * hit.card ≤ M₀ by exact_mod_cast hBound.trans hM₀).trans hM
  have h := exchangeNumberTailMean_le_two_multiple_of_intersections μ U F
    (pairwise_disjoint_sparseProbeRelativeAnchorCells_of_separation L hH origin hSep) hFine
    (fun h ↦ measurableSet_sparseProbeRelativeAnchorCell L H (origin h.1) h.2)
    (fun q ↦ measurableSet_torusMeshCell L q.val) hUnion hCard
  rw [← Finset.sum_coe_sort mesh (fun q ↦ ∫ p, (localMultipleCount (torusMeshCell L q) p : ℝ) ∂μ)]
  exact h

end
end BoseEinstein

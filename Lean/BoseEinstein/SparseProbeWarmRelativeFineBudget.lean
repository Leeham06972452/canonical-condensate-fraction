import BoseEinstein.SparseProbeWarmRelativeFinePatch
import BoseEinstein.SparseProbeWarmRelativePhysicalOccupancy

/-! The two physical fine multiple-count budgets pay for the relative
anchor occupancy tail and the separate shifted-cell clearance test. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped Classical

noncomputable section

/-- The exact relative anchor loss is small when the ordinary fine patch
and the shifted fine cells near the coarse guards have small multiple counts. -/
theorem exists_sparseProbeWarmRelative_occupancyBudget_of_fineCounts {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M₀ : ℕ, ∀ (L : SideLength) {m n fine : ℕ} (_hn : 0 < n) (coarse : Finset (Child m))
      {ι : Type*} [Fintype ι] [LinearOrder ι] (ν : Measure (ι → Torus L)) [IsFiniteMeasure ν]
      (origin : coarse → Point) {H δ V : ℝ}, 1 ≤ H → r₀ ≤ torusMeshWidth L n →
      (Pairwise fun i j ↦ 30 * H ≤ torusDistance L
        (localTorusPositionProject L (origin i)) (localTorusPositionProject L (origin j))) →
      ∀ M ≥ M₀,
      let U (c : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell L H (origin c.1) c.2
      let F (i : sparseProbeWarmFineAnchorCells L (n := fine) coarse) := halfShiftedTorusMeshCell L i.val.1 i.val.2
      let patch := sparseProbeWarmRelativeFinePatch L H origin n
      (∑ j ∈ patch, ∫ x, (localMultipleCount (torusMeshCell L j) x : ℝ) ∂ν) ≤ δ / 36 * V →
      (∑ i, ∫ x, (localMultipleCount (F i) x : ℝ) ∂ν) ≤ δ / 36 * V →
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ x, (localMultipleCount (F i) x : ℝ) ∂ν) ≤ δ / 6 * V := by
  obtain ⟨M₀, hTail⟩ := exists_sparseProbeWarmRelative_numberTail_le_physicalMesh hr₀
  refine ⟨M₀, ?_⟩
  intro L m n fine hn coarse ι _ _ ν _ origin H δ V hH hFine hSep M hM U F patch hMultiple hGap
  have hC := sparseProbeWarm_relativeCoordinateSeparation L hH origin hSep
  have h := hTail L hn hFine ν origin (by linarith only [hH]) hC patch
    (fun i c _ hx ↦ sparseProbeWarmRelativeFinePatch_cover L H origin hn i c hx) M hM
  change exchangeNumberTailMean ν U M ≤ _ at h
  linarith only [h, hMultiple, hGap]

end
end BoseEinstein

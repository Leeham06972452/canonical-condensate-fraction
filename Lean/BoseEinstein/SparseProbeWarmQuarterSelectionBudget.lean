import BoseEinstein.SparseProbeWarmQuarterOldRoots
import BoseEinstein.SparseProbeWarmQuarterShortCount
import BoseEinstein.SparseProbeRetainedDensity

/-! The short-cycle, displacement, and occupancy costs for the warm old supply. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

/-- The shifted fine mesh cells used to charge close pairs at the actual
anchors. Only cells touching the triple coarse cubes are needed. -/
abbrev sparseProbeWarmFineAnchorCells (L : SideLength) {m n : ℕ} (coarse : Finset (Child m)) :=
  {i : (Fin 3 → Bool) × Child n //
    ∃ q ∈ coarse, (halfShiftedTorusMeshCell L i.1 i.2 ∩ sparseProbeGuard L q).Nonempty}

/-- The old long roots in a selected coarse cell that fail one or both
displacement tests. Each root is charged at most once. -/
def sparseProbeWarmFarOldRoots (b : Box) {m : ℕ} (coarse : Finset (Child m)) (k : ℕ)
    (R : ℝ) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  (canonicalTerminalLongLabels b (exchangeCoarseMeshRegion b.side coarse) (halfPieces k) p).filter
    (fun root ↦ ∃ d, R < torusDistance b.side (canonicalPhaseZeroPosition b root p)
      (sparseProbeWarmOldAnchor b k d p root))

private theorem sparseProbeWarmFarOldRoots_eq_filter_not (b : Box) {m : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) (R : ℝ) (p : CanonicalLoopSample b) :
    sparseProbeWarmFarOldRoots b coarse k R p =
    (canonicalTerminalLongLabels b (exchangeCoarseMeshRegion b.side coarse) (halfPieces k) p).filter
      (fun root ↦ ¬ ∀ d, torusDistance b.side (canonicalPhaseZeroPosition b root p)
        (sparseProbeWarmOldAnchor b k d p root) ≤ R) := by
  simp only [sparseProbeWarmFarOldRoots, not_forall, not_le]

theorem measurableSet_mem_sparseProbeWarmFarOldRoots (b : Box) {m : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) (R : ℝ) (i : Fin b.particles) :
    MeasurableSet {p | i ∈ sparseProbeWarmFarOldRoots b coarse k R p} := by
  let A := exchangeCoarseMeshRegion b.side coarse
  have hA := measurableSet_exchangeCoarseMeshRegion b.side coarse
  have hEq : {p | i ∈ sparseProbeWarmFarOldRoots b coarse k R p} =
      sparseProbeCanonicalEligible b A (halfPieces k) i \ {p | i ∈ sparseProbeWarmNearOldRoots b coarse k R p} := by
    ext p
    simp only [sparseProbeWarmFarOldRoots_eq_filter_not, mem_ofPred_eq, mem_sdiff,
      sparseProbeWarmNearOldRoots, sparseProbeCanonicalEligible, A, Finset.mem_filter]
    tauto
  rw [hEq]
  exact (measurableSet_sparseProbeCanonicalEligible b hA (halfPieces k) i).diff
    (measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R i)

/-- Exactly split the long-cycle mean into near roots and its rejected tail. -/
theorem integral_sparseProbeWarmNearOldRoots_add_far (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (k : ℕ) (R : ℝ) (η : Measure (CanonicalLoopSample b)) [IsFiniteMeasure η] :
    (∫ p, ((sparseProbeWarmNearOldRoots b coarse k R p).card : ℝ) ∂η) +
      (∫ p, ((sparseProbeWarmFarOldRoots b coarse k R p).card : ℝ) ∂η) =
      ∫ p, ((canonicalTerminalLongLabels b (exchangeCoarseMeshRegion b.side coarse)
        (halfPieces k) p).card : ℝ) ∂η := by
  have hNear (i : Fin b.particles) := measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R i
  have hFar (i : Fin b.particles) := measurableSet_mem_sparseProbeWarmFarOldRoots b coarse k R i
  rw [← integral_add (integrable_sparseProbeLabelCount _ hNear) (integrable_sparseProbeLabelCount _ hFar)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← Nat.cast_add, sparseProbeWarmNearOldRoots, sparseProbeWarmFarOldRoots_eq_filter_not,
    Finset.card_filter_add_card_filter_not]

set_option maxHeartbeats 1350000 in
/-- The expected number of near roots pays for the surviving roots and
the two occupancy exclusions at the original midpoint cut. -/
theorem integral_sparseProbeWarmSelectedOldRoots_add_occupancy_ge (b : Box) {m n f : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) {R clearance : ℝ} (M : ℕ)
    (hf : 0 < f) (hR : R ≤ torusMeshWidth b.side m)
    (hFine : 4 * clearance < torusMeshWidth b.side f / 2)
    (η : Measure (CanonicalLoopSample b)) [IsFiniteMeasure η] :
    let ν := η.map (fun p ↦ p.2.1.1)
    let unit (i : sparseProbeWarmAnchorCells b.side (n := n) coarse) := torusMeshCell b.side i.val
    let fine (i : sparseProbeWarmFineAnchorCells b.side (n := f) coarse) :=
      halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    (∫ p, ((sparseProbeWarmNearOldRoots b coarse k R p).card : ℝ) ∂η) ≤
      (∫ p, ((sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p).card : ℝ) ∂η) +
        2 * (exchangeNumberTailMean ν unit M + ∑ i, ∫ z, (localMultipleCount (fine i) z : ℝ) ∂ν) := by
  intro ν unit fine
  let near : Set (Torus b.side × Torus b.side) := {q | torusDistance b.side q.1 q.2 ≤ 4 * clearance}
  have hNear : MeasurableSet near :=
    (isClosed_le (continuous_torusDistance b.side) continuous_const).measurableSet
  have hLabel (d : Fin 2) (i j : Fin b.particles) : MeasurableSet {p : CanonicalLoopSample b |
      sparseProbeWarmAnchorLabel b k d p i = j} := by
    let label (σ : Equiv.Perm (Fin b.particles)) : Fin b.particles :=
      let α := wholePeriodCenteredStart σ k
      (if d = 0 then α else (σ ^ halfPieces k) * α) i
    exact ((measurable_of_countable label).comp measurable_fst) (measurableSet_singleton j)
  have h := integral_card_sparseProbeGoodRoots_add_loss_ge η (sparseProbeWarmNearOldRoots b coarse k R)
    (fun _ p ↦ p.2.1.1) (fun d p ↦ sparseProbeWarmAnchorLabel b k d p) unit fine near M
    (measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R) (fun _ ↦ measurable_snd.fst.fst)
    hLabel (fun i ↦ measurableSet_torusMeshCell b.side i.val)
    (fun i ↦ measurableSet_halfShiftedTorusMeshCell b.side i.val.1 i.val.2) hNear ?_
  · simpa only [Fin.sum_univ_two, ← two_mul, sparseProbeWarmSelectedOldRoots] using h
  · filter_upwards with p d i hi j _ hj
    obtain ⟨hLong, hDist⟩ := Finset.mem_filter.mp hi
    obtain ⟨q, hq, hPos⟩ : ∃ q ∈ coarse, canonicalPhaseZeroPosition b i p ∈ torusMeshCell b.side q := by
      simpa only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop] using (Finset.mem_filter.mp hLong).2.1
    have hGuard := mem_sparseProbeGuard_of_dist_le b.side q hPos ((hDist d).trans hR)
    have hClose : torusDistance b.side (sparseProbeWarmOldAnchor b k d p i) (p.2.1.1 j) <
        torusMeshWidth b.side f / 2 := (show _ ≤ 4 * clearance from hj).trans_lt hFine
    obtain ⟨shift, cell, hAnchor, hOther⟩ := exists_halfShiftedTorusMeshCell_of_close b.side hf hClose
    exact ⟨⟨(shift, cell), q, hq, sparseProbeWarmOldAnchor b k d p i, hAnchor, hGuard⟩, hAnchor, hOther⟩

/-- The coarse mesh volume is the number of selected cells times the
physical volume of one cell. -/
theorem volumeReal_sparseProbeWarmCoarseRegion (L : SideLength) {m : ℕ}
    (hm : 0 < m) (coarse : Finset (Child m)) :
    volume.real (exchangeCoarseMeshRegion L coarse) = (coarse.card : ℝ) * torusMeshWidth L m ^ 3 := by
  have hwidth : 0 ≤ torusMeshWidth L m := div_nonneg L.property.le (Nat.cast_nonneg _)
  have hDisj : (↑coarse : Set (Child m)).PairwiseDisjoint (torusMeshCell L) :=
    (pairwise_disjoint_torusMeshCell L hm).set_pairwise _
  rw [Measure.real, exchangeCoarseMeshRegion,
    measure_biUnion_finset hDisj (fun i _ ↦ measurableSet_torusMeshCell L i)]
  simp only [volume_torusMeshCell L hm, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hwidth _)]

end
end BoseEinstein

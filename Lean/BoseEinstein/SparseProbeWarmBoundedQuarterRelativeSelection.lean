import BoseEinstein.SparseProbeWarmBoundedQuarterSelectedSupply
import BoseEinstein.SparseProbeWarmQuarterCoarseRoots
import BoseEinstein.SparseProbeWarmUnitAnchorCover

/-! Select the old roots using the relative unit cells tested by the bath estimate. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal
open private measurableSet_warmAnchorLabel_eq from BoseEinstein.SparseProbeWarmQuarterOldRoots
open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

/-- The retained roots test both original midpoint anchors against all
relative unit cells and the required physical clearance. -/
def sparseProbeWarmBoundedRelativeOldRoots (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) (H R clearance : ℝ) (M : ℕ)
    (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  sparseProbeGoodRoots (sparseProbeWarmNearOldRoots b coarse k R p) (fun _ ↦ p.2.1.1)
    (fun d ↦ sparseProbeWarmAnchorLabel b k d p)
    (fun h : coarse × SparseProbeAnchorOffset H ↦ sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2)
    {q | torusDistance b.side q.1 q.2 ≤ 4 * clearance} M

theorem measurableSet_mem_sparseProbeWarmBoundedRelativeOldRoots (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) (H R clearance : ℝ) (M : ℕ) (i : Fin b.particles) :
    MeasurableSet {p | i ∈ sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p} :=
  measurableSet_mem_sparseProbeGoodRoots (sparseProbeWarmNearOldRoots b coarse k R)
    (fun _ p ↦ p.2.1.1) (fun d p ↦ sparseProbeWarmAnchorLabel b k d p)
    (fun h : coarse × SparseProbeAnchorOffset H ↦ sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2)
    (fun h ↦ measurableSet_sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2)
    ((isClosed_le (continuous_torusDistance b.side) continuous_const).measurableSet) M i
    (measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R i) (fun _ ↦ measurable_snd.fst.fst)
    (fun d l ↦ measurableSet_warmAnchorLabel_eq b k d i l)

/-- The selected roots in one physical coarse source are read entirely from
the old permutation and endpoints. -/
def sparseProbeWarmRelativeCoarseRoots (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) (H R clearance : ℝ) (M : ℕ) (i : coarse)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) : Finset (Fin b.particles) :=
  (sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M (sparseProbeEndpointRecord b σ p)).filter
    (fun r ↦ canonicalPhaseZeroPosition b r (sparseProbeEndpointRecord b σ p) ∈ torusMeshCell b.side i.val)

theorem measurableSet_mem_sparseProbeWarmRelativeCoarseRoots (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) (H R clearance : ℝ) (M : ℕ) (i : coarse)
    (σ : Equiv.Perm (Fin b.particles)) (r : Fin b.particles) :
    MeasurableSet {p | r ∈ sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i σ p} := by
  have hRecord := measurable_sparseProbeEndpointRecord b σ
  have hPos : Measurable (canonicalPhaseZeroPosition b r) := (measurable_pi_apply r).comp measurable_snd.fst.snd
  have h := (measurableSet_mem_sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M r).inter
    (hPos (measurableSet_torusMeshCell b.side i.val))
  convert h.preimage hRecord using 1
  ext p
  simp only [sparseProbeWarmRelativeCoarseRoots, Finset.mem_filter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- Relative retention yields exactly the chart-specific pass condition
used for every common offset in the canonical bath estimate. -/
theorem sparseProbeWarmRelativeCoarseRoots_pass (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) {H R clearance : ℝ} (M : ℕ) (i : coarse)
    (p : CanonicalLoopSample b) (r : Fin b.particles)
    (hr : r ∈ sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1)
    {gap : ℝ} (hGap : gap ≤ 4 * clearance) (c : SparseProbeAnchorOffset H) (d : Fin 2) :
    sparseProbeAnchorPass (fun j ↦ sparseProbeRelativeAnchorCell b.side H (origin j) c)
      {xy | torusDistance b.side xy.1 xy.2 ≤ gap} M p.2.1.1 (sparseProbeWarmAnchorLabel b k d p r) := by
  have hRoot : r ∈ sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p := (Finset.mem_filter.mp hr).1
  have h := (mem_sparseProbeGoodRoots.mp hRoot).2 d
  exact ⟨fun h' hh' ↦ h.1 (h', c) hh', fun l hl hh ↦ h.2 l hl (le_trans hh hGap)⟩

/-- The exact live-root anchors are in the triple guard of the selected
coarse source. -/
theorem sparseProbeWarmRelativeCoarseRoots_guard (b : Box) {m : ℕ} (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) {H R clearance : ℝ} (M : ℕ) (i : coarse)
    (p : CanonicalLoopSample b) (r : Fin b.particles) (hR : R ≤ torusMeshWidth b.side m)
    (hr : r ∈ sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1) :
    halfPieces k < rootedCycleLength p.1 r ∧
      ∀ d, sparseProbeWarmOldAnchor b k d p r ∈ sparseProbeGuard b.side i.val := by
  have him : r ∈ (sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p).filter
    (fun l ↦ canonicalPhaseZeroPosition b l p ∈ torusMeshCell b.side i.val) := hr
  obtain ⟨hKeep, hHome⟩ := Finset.mem_filter.mp him
  obtain ⟨hLong, hDist⟩ := Finset.mem_filter.mp (mem_sparseProbeGoodRoots.mp hKeep).1
  exact ⟨(Finset.mem_filter.mp hLong).2.2, fun d ↦
    mem_sparseProbeGuard_of_dist_le b.side i.val hHome ((hDist d).trans hR)⟩

/-- A quarter target in its actual coarse source is within four coarse
widths of each stitched physical anchor. -/
theorem sparseProbeWarmRelativeCoarseRoots_stitchReach (b : Box) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k : ℕ) {H R clearance : ℝ} (M : ℕ) (i : coarse)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b × WholePeriodPathArray b) (r : Fin b.particles)
    (hr : r ∈ sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i σ p.1)
    (hR : R ≤ torusMeshWidth b.side m) (hl : halfPieces k < rootedCycleLength σ r) :
    let s := sparseWholePeriodStitch b T k σ r hl
    let root := sparseWholePeriodActiveRoot b T k σ r hl
    ∀ x ∈ torusMeshCell b.side i.val, ∀ d : Bool,
      torusDistance b.side (s.sparseWholePeriodAnchor root (s.sparseRootExterior root p).1 d) x ≤
        4 * torusMeshWidth b.side m := by
  intro s root x hx d
  let old := sparseProbeEndpointRecord b σ p.1
  have h := (sparseProbeWarmRelativeCoarseRoots_guard b coarse origin k M i old r hR hr).2
  have hAnchor (e : Fin 2) :
      s.sparseWholePeriodAnchor root (s.sparseRootExterior root p).1 (e = 0) = sparseProbeWarmOldAnchor b k e old r :=
    sparseWholePeriodAnchor_eq_warmAnchorLabel b T k old r hl e
  cases d
  · rw [show s.sparseWholePeriodAnchor root (s.sparseRootExterior root p).1 false =
      sparseProbeWarmOldAnchor b k 1 old r from hAnchor 1]
    exact torusDistance_le_four_mul_of_mem_sparseProbeGuard b.side hm i.val hx (h 1)
  · rw [show s.sparseWholePeriodAnchor root (s.sparseRootExterior root p).1 true =
      sparseProbeWarmOldAnchor b k 0 old r from hAnchor 0]
    exact torusDistance_le_four_mul_of_mem_sparseProbeGuard b.side hm i.val hx (h 0)

/-- The Euclidean origin projecting to the physical coarse mesh center. -/
def sparseProbeWarmCoarseOrigin (L : SideLength) {m : ℕ} (i : Child m) : Fin 3 → ℝ :=
  fun d ↦ torusMeshWidth L m * ((i d).val + 1 / 2)

theorem sparseProbeWarmCoarseOrigin_target (L : SideLength) {m : ℕ} (i : Child m)
    {H : ℝ} (hH : torusMeshWidth L m ≤ H) {x : Torus L} (hx : x ∈ torusMeshCell L i) (l : Fin 3) :
    dist (localTorusPositionProject L (sparseProbeWarmCoarseOrigin L i) l) (x l) ≤ 3 * H / 2 := by
  have h := coordinateDist_meshCenter_le_of_mem_cell L i hx l
  change dist (torusMeshCenter L i l) (x l) ≤ _
  have hWidth : 0 ≤ torusMeshWidth L m := div_nonneg L.property.le (Nat.cast_nonneg _)
  exact h.trans (by linarith only [hH, hWidth])

/-- The selected indices are partitioned exactly among the home coarse cubes. -/
theorem sparseProbeWarmRelativeCoarseRoots_sum_card (b : Box) {m : ℕ} (hm : 0 < m)
    (coarse : Finset (Child m)) (origin : coarse → Fin 3 → ℝ) (k : ℕ) (H R clearance : ℝ) (M : ℕ)
    (p : CanonicalLoopSample b) :
    (∑ i : coarse, ((sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1).card : ℝ≥0∞)) =
      ((sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p).card : ℝ≥0∞) := by
  let S := sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p
  change (∑ i : coarse, ((S.filter (fun r ↦ canonicalPhaseZeroPosition b r p ∈ torusMeshCell b.side i.val)).card : ℝ≥0∞)) = _
  simp only [← Finset.sum_boole (R := ℝ≥0∞), Finset.sum_comm (s := Finset.univ) (t := S)]
  calc
    _ = ∑ _r ∈ S, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hLong := (Finset.mem_filter.mp (mem_sparseProbeGoodRoots.mp hr).1).1
      obtain ⟨i, hi, hHome⟩ : ∃ i ∈ coarse, canonicalPhaseZeroPosition b r p ∈ torusMeshCell b.side i := by
        simpa only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop] using (Finset.mem_filter.mp hLong).2.1
      let j : coarse := ⟨i, hi⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · exact ite_eq_left hHome
      · intro l _ hl
        refine ite_eq_right fun hl' ↦ ?_
        have hne : i ≠ l.val := fun he ↦ hl (Subtype.ext he.symm)
        exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell b.side hm hne) hHome hl'
    _ = _ := by simp [S]

set_option maxHeartbeats 1800000 in
/-- The exact midpoint law bounds losses for the same relative chart
occupancy test that is used in the bounded bath estimate. -/
theorem integral_sparseProbeWarmBoundedRelativeOldRoots_add_occupancy_ge (b : Box) {m f : ℕ}
    (coarse : Finset (Child m)) (origin : coarse → Fin 3 → ℝ) (k : ℕ) {H R clearance : ℝ} (M : ℕ)
    (hf : 0 < f) (hR : R ≤ torusMeshWidth b.side m) (hFine : 4 * clearance < torusMeshWidth b.side f / 2)
    (η : Measure (CanonicalLoopSample b)) [IsFiniteMeasure η] :
    let ν := η.map (fun p ↦ p.2.1.1)
    let unit (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2
    let fine (i : sparseProbeWarmFineAnchorCells b.side (n := f) coarse) :=
      halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    (∫ p, ((sparseProbeWarmNearOldRoots b coarse k R p).card : ℝ) ∂η) ≤
      (∫ p, ((sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p).card : ℝ) ∂η) +
        2 * (exchangeNumberTailMean ν unit M + ∑ i, ∫ z, (localMultipleCount (fine i) z : ℝ) ∂ν) := by
  intro ν unit fine
  let near : Set (Torus b.side × Torus b.side) := {q | torusDistance b.side q.1 q.2 ≤ 4 * clearance}
  have h := integral_card_sparseProbeGoodRoots_add_loss_ge η (sparseProbeWarmNearOldRoots b coarse k R)
    (fun _ p ↦ p.2.1.1) (fun d p ↦ sparseProbeWarmAnchorLabel b k d p) unit fine near M
    (measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R) (fun _ ↦ measurable_snd.fst.fst)
    (measurableSet_warmAnchorLabel_eq b k)
    (fun i ↦ measurableSet_sparseProbeRelativeAnchorCell b.side H (origin i.1) i.2)
    (fun i ↦ measurableSet_halfShiftedTorusMeshCell b.side i.val.1 i.val.2)
    ((isClosed_le (continuous_torusDistance b.side) continuous_const).measurableSet) ?_
  · simpa only [Fin.sum_univ_two, ← two_mul, sparseProbeWarmBoundedRelativeOldRoots] using h
  · filter_upwards with p d i hi j _ hj
    obtain ⟨hLong, hDist⟩ := Finset.mem_filter.mp hi
    obtain ⟨q, hq, hPos⟩ : ∃ q ∈ coarse, canonicalPhaseZeroPosition b i p ∈ torusMeshCell b.side q := by
      simpa only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop] using (Finset.mem_filter.mp hLong).2.1
    have hGuard := mem_sparseProbeGuard_of_dist_le b.side q hPos ((hDist d).trans hR)
    have hClose : torusDistance b.side (sparseProbeWarmOldAnchor b k d p i) (p.2.1.1 j) <
        torusMeshWidth b.side f / 2 := (show _ ≤ 4 * clearance from hj).trans_lt hFine
    obtain ⟨shift, cell, hAnchor, hOther⟩ := exists_halfShiftedTorusMeshCell_of_close b.side hf hClose
    exact ⟨⟨(shift, cell), q, hq, sparseProbeWarmOldAnchor b k d p i, hAnchor, hGuard⟩, hAnchor, hOther⟩

set_option maxHeartbeats 2100000 in
/-- In the actual bounded maximizing sector the coarse filling supplies
enough of the roots that pass the relative unit-cell and fine-pair tests. -/
theorem lintegral_sparseProbeWarmBoundedQuarter_relativeSupply_ge
    (b : Box) (a : BoundedRepulsion) (T : Temperature) {m n fine : ℕ}
    (hm : 0 < m) (hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) (j : Fin (b.particles + 1)) (k M : ℕ)
    {H R clearance thermal δ : ℝ}
    (hR : R ≤ torusMeshWidth b.side m) (hFine : 4 * clearance < torusMeshWidth b.side fine / 2) :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
    let U (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b (.bounded a) T w (-1) μ =
      staticFieldSectorRatio b (.bounded a) T w (-1) μ j →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B C (fun _ ↦ univ) p ∂η) →
    (∑ l ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    (∫ p, ((sparseProbeWarmFarOldRoots B coarse k R p).card : ℝ) ∂η) ≤ δ / 12 * V →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i p.1 p.2.1).card ∂η := by
  intro B w η ν C V U F hActive hCoarse hThermal hFar hOcc
  let v := Interaction.bounded a
  have hZj := boundedPartitionFunction_pos B a T
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le (sparseProbeQuarterField_le b.side S hε x)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure B v T) := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
    (measurable_canonicalStaticFieldOccupation B T hw) (abs_canonicalStaticFieldOccupation_le B T hwAbs) _
  have hC : MeasurableSet C := measurableSet_exchangeCoarseMeshRegion b.side coarse
  have hVol : volume.real C = V := volumeReal_sparseProbeWarmCoarseRegion b.side hm coarse
  have hShort := (integral_sparseProbeBoundedQuarter_activeShortCount_le b a T S hε μ j (halfPieces k) hC
    hActive).trans (mul_le_mul_of_nonneg_left hThermal measureReal_nonneg)
  rw [hVol] at hShort
  change (∫ p, canonicalTerminalCount B C (fun i ↦ {σ | rootedCycleLength σ i ≤ halfPieces k}) p ∂η) ≤
    V * (thermal + δ / 12) at hShort
  have hSplit := sparseProbe_integral_retained_add_short B hC (halfPieces k) η
  have hDisplacement := integral_sparseProbeWarmNearOldRoots_add_far B coarse k R η
  have hCongestion := integral_sparseProbeWarmBoundedRelativeOldRoots_add_occupancy_ge B coarse origin k (H := H) M hf hR hFine η
  let roots := sparseProbeWarmBoundedRelativeOldRoots B coarse origin k H R clearance M
  have hCount : δ / 6 * V ≤ ∫ p, ((roots p).card : ℝ) ∂η := by
    change _ ≤ (∫ p, ((roots p).card : ℝ) ∂η) +
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) at hCongestion
    linarith only [hCoarse, hShort, hSplit, hDisplacement, hFar, hCongestion, hOcc]
  have hInt : Integrable (fun p ↦ ((roots p).card : ℝ)) η :=
    integrable_sparseProbeLabelCount roots (measurableSet_mem_sparseProbeWarmBoundedRelativeOldRoots B coarse origin k H R clearance M)
  have hL := ENNReal.ofReal_le_ofReal hCount
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at hL
  simp only [ENNReal.ofReal_natCast] at hL
  have hMeas (i : coarse) : Measurable (fun p : CanonicalLoopSample B ↦
      ((sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i p.1 p.2.1).card : ℝ≥0∞)) := by
    apply measurable_from_prod_countable_right
    intro σ
    have hCard := (Finset.measurable_fun_sum Finset.univ fun l _ ↦
      measurable_const.ite ((measurableSet_mem_sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i σ l).preimage
        measurable_fst) measurable_const : Measurable (fun p : LoopPathSample B ↦ ∑ l : Fin B.particles,
          if l ∈ sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i σ p.1 then (1 : ℝ≥0∞) else 0))
    convert hCard using 1
    ext p
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hMeas i)]
  exact hL.trans_eq (lintegral_congr fun p ↦
    (sparseProbeWarmRelativeCoarseRoots_sum_card B hm coarse origin k H R clearance M p).symm)

end
end BoseEinstein

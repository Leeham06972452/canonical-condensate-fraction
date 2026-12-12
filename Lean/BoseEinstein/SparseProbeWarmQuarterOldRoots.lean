import BoseEinstein.SparseProbeWarmAnchorBathGap
import BoseEinstein.SparseProbeGeometry
import BoseEinstein.ExchangeCoarseTiltedDensity
import BoseEinstein.SparseProbeRetainedSupply

/-! Select the old roots of the warm quarter probe on the physical coarse mesh. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

set_option maxHeartbeats 1200000

noncomputable section

/-- The anchor is the old particle at the midpoint cut selected by the
permutation of the specified side of the warm root. -/
def sparseProbeWarmOldAnchor (b : Box) (k : ℕ) (d : Fin 2)
    (p : CanonicalLoopSample b) (root : Fin b.particles) : Torus b.side :=
  p.2.1.1 (sparseProbeWarmAnchorLabel b k d p root)

theorem measurable_sparseProbeWarmOldAnchor (b : Box) (k : ℕ) (d : Fin 2)
    (root : Fin b.particles) : Measurable (fun p ↦ sparseProbeWarmOldAnchor b k d p root) := by
  apply measurable_from_prod_countable_right
  intro σ
  let α := wholePeriodCenteredStart σ k
  let j := (if d = 0 then α else (σ ^ halfPieces k) * α) root
  exact (measurable_pi_apply j).comp measurable_fst.fst

/-- The candidates that survive the long-cycle cutoff and both displacement
tests. The test is attached to the old root's actual coarse mesh cell. -/
def sparseProbeWarmNearOldRoots (b : Box) {m : ℕ} (coarse : Finset (Child m)) (k : ℕ)
    (R : ℝ) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  (canonicalTerminalLongLabels b (exchangeCoarseMeshRegion b.side coarse) (halfPieces k) p).filter
    (fun root ↦ ∀ d, torusDistance b.side (canonicalPhaseZeroPosition b root p)
      (sparseProbeWarmOldAnchor b k d p root) ≤ R)

set_option backward.isDefEq.respectTransparency false in
theorem measurableSet_mem_sparseProbeWarmNearOldRoots (b : Box) {m : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) (R : ℝ) (root : Fin b.particles) :
    MeasurableSet {p | root ∈ sparseProbeWarmNearOldRoots b coarse k R p} := by
  have hRoot : Measurable (canonicalPhaseZeroPosition b root) :=
    (measurable_pi_apply root).comp measurable_snd.fst.snd
  let near : Set (Torus b.side × Torus b.side) :=
    {q | torusDistance b.side q.1 q.2 ≤ R}
  have hNearMeas : MeasurableSet near :=
    (isClosed_le (continuous_torusDistance b.side) continuous_const).measurableSet
  have hNear (d : Fin 2) : MeasurableSet {p : CanonicalLoopSample b |
      torusDistance b.side (canonicalPhaseZeroPosition b root p)
        (sparseProbeWarmOldAnchor b k d p root) ≤ R} := by
    change MeasurableSet ((fun p ↦ (canonicalPhaseZeroPosition b root p,
      sparseProbeWarmOldAnchor b k d p root)) ⁻¹' near)
    exact (hRoot.prodMk (measurable_sparseProbeWarmOldAnchor b k d root)) hNearMeas
  have hLong := measurableSet_sparseProbeCanonicalEligible b
    (measurableSet_exchangeCoarseMeshRegion b.side coarse) (halfPieces k) root
  have hEq : {p | root ∈ sparseProbeWarmNearOldRoots b coarse k R p} =
      sparseProbeCanonicalEligible b (exchangeCoarseMeshRegion b.side coarse) (halfPieces k) root ∩
        ⋂ d : Fin 2, {p | torusDistance b.side (canonicalPhaseZeroPosition b root p)
          (sparseProbeWarmOldAnchor b k d p root) ≤ R} := by
    ext p
    simp only [sparseProbeWarmNearOldRoots, sparseProbeCanonicalEligible, mem_ofPred_eq,
      mem_inter_iff, mem_iInter, Finset.mem_filter]
  rw [hEq]
  exact hLong.inter (MeasurableSet.iInter hNear)

/-- The unit mesh cells meeting any triple coarse cube. These are the
only cells the anchor congestion budget has to inspect. -/
abbrev sparseProbeWarmAnchorCells (L : SideLength) {m n : ℕ} (coarse : Finset (Child m)) :=
  {i : Child n // ∃ q ∈ coarse, (torusMeshCell L i ∩ sparseProbeGuard L q).Nonempty}

/-- The retained old labels in the exact chronological sample. The two
occupancy tests are applied to the actual midpoint configuration. -/
def sparseProbeWarmSelectedOldRoots (b : Box) {m n : ℕ} (coarse : Finset (Child m)) (k : ℕ)
    (R clearance : ℝ) (M : ℕ) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  sparseProbeGoodRoots (sparseProbeWarmNearOldRoots b coarse k R p)
    (fun _ ↦ p.2.1.1) (fun d ↦ sparseProbeWarmAnchorLabel b k d p)
    (fun i : sparseProbeWarmAnchorCells b.side (n := n) coarse ↦ torusMeshCell b.side i.val)
    {q | torusDistance b.side q.1 q.2 ≤ 4 * clearance} M

private theorem measurableSet_warmAnchorLabel_eq (b : Box) (k : ℕ) (d : Fin 2)
    (i j : Fin b.particles) : MeasurableSet {p : CanonicalLoopSample b |
      sparseProbeWarmAnchorLabel b k d p i = j} := by
  let f (σ : Equiv.Perm (Fin b.particles)) : Fin b.particles :=
    let α := wholePeriodCenteredStart σ k
    (if d = 0 then α else (σ ^ halfPieces k) * α) i
  exact ((measurable_of_countable f).comp measurable_fst) (measurableSet_singleton j)

theorem measurableSet_mem_sparseProbeWarmSelectedOldRoots (b : Box) {m n : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) (R clearance : ℝ) (M : ℕ) (root : Fin b.particles) :
    MeasurableSet {p | root ∈ sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p} := by
  exact measurableSet_mem_sparseProbeGoodRoots (sparseProbeWarmNearOldRoots b coarse k R)
    (fun _ p ↦ p.2.1.1) (fun d p ↦ sparseProbeWarmAnchorLabel b k d p)
    (fun i : sparseProbeWarmAnchorCells b.side (n := n) coarse ↦ torusMeshCell b.side i.val)
    (fun i ↦ measurableSet_torusMeshCell b.side i.val)
    (measurableSet_le (continuous_torusDistance b.side).measurable measurable_const) M root
    (measurableSet_mem_sparseProbeWarmNearOldRoots b coarse k R root) (fun _ ↦ measurable_snd.fst.fst)
    (measurableSet_warmAnchorLabel_eq b k · root ·)

/-- Every selected root has both actual anchor positions in its own
triple coarse cube. Its anchor passes the cap on every containing unit
mesh cell and has strict separation from every other midpoint label. -/
theorem sparseProbeWarmSelectedOldRoots_spec (b : Box) {m n : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) {R clearance : ℝ} (M : ℕ)
    (hR : R ≤ torusMeshWidth b.side m) (p : CanonicalLoopSample b) (root : Fin b.particles)
    (hRoot : root ∈ sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p) :
    halfPieces k < rootedCycleLength p.1 root ∧
    ∃ q ∈ coarse, canonicalPhaseZeroPosition b root p ∈ torusMeshCell b.side q ∧ ∀ d,
      sparseProbeWarmOldAnchor b k d p root ∈ sparseProbeGuard b.side q ∧
      torusDistance b.side (canonicalPhaseZeroPosition b root p)
        (sparseProbeWarmOldAnchor b k d p root) ≤ R ∧
      (∀ i : Child n, sparseProbeWarmOldAnchor b k d p root ∈ torusMeshCell b.side i →
        localNumber (torusMeshCell b.side i) p.2.1.1 ≤ M) ∧
      ∀ i : Fin b.particles, i ≠ sparseProbeWarmAnchorLabel b k d p root →
        4 * clearance < torusDistance b.side (sparseProbeWarmOldAnchor b k d p root) (p.2.1.1 i) := by
  obtain ⟨hNear, hPass⟩ := mem_sparseProbeGoodRoots.mp hRoot
  obtain ⟨hLong, hDist⟩ := Finset.mem_filter.mp hNear
  have hLong' := (Finset.mem_filter.mp hLong).2
  obtain ⟨q, hq, hPos⟩ : ∃ q ∈ coarse,
      canonicalPhaseZeroPosition b root p ∈ torusMeshCell b.side q := by
    simpa only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop] using hLong'.1
  refine ⟨hLong'.2, q, hq, hPos, fun d ↦ ?_⟩
  have hGuard := mem_sparseProbeGuard_of_dist_le b.side q hPos ((hDist d).trans hR)
  refine ⟨hGuard, hDist d, fun i hi ↦ ?_, fun i hi ↦ lt_of_not_ge ((hPass d).2 i hi)⟩
  exact (hPass d).1 ⟨i, q, hq, sparseProbeWarmOldAnchor b k d p root, hi, hGuard⟩ hi

/-- Each surviving anchor occupies an actual cell of any positive-sized
anchor mesh used in the definition, and that cell has the required cap. -/
theorem sparseProbeWarmSelectedOldRoots_exists_anchorCell (b : Box) {m n : ℕ} (hn : 0 < n)
    (coarse : Finset (Child m)) (k : ℕ) {R clearance : ℝ} (M : ℕ)
    (hR : R ≤ torusMeshWidth b.side m) (p : CanonicalLoopSample b) (root : Fin b.particles)
    (hRoot : root ∈ sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p) (d : Fin 2) :
    ∃ i : Child n, sparseProbeWarmOldAnchor b k d p root ∈ torusMeshCell b.side i ∧
      localNumber (torusMeshCell b.side i) p.2.1.1 ≤ M := by
  obtain ⟨_, _, _, _, hAnchor⟩ := sparseProbeWarmSelectedOldRoots_spec b coarse k M hR p root hRoot
  obtain ⟨i, hi⟩ := exists_mem_torusMeshCell b.side hn (sparseProbeWarmOldAnchor b k d p root)
  exact ⟨i, hi, (hAnchor d).2.2.1 i hi⟩

/-- Express the arm threshold using the total two-arm duration. -/
theorem sparseProbeWarm_displacement_threshold (D l : ℝ) :
    Real.sqrt 2 * D * Real.sqrt (2 * l) / 2 = D * Real.sqrt l := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (Real.sqrt 2 ^ 2 / 2) * (D * Real.sqrt l) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (by norm_num), one_mul]

end
end BoseEinstein

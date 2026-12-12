import BoseEinstein.SparseProbeWarmEndpointRecords
import BoseEinstein.SparseProbeWarmQuarterOldRoots
import BoseEinstein.SparseProbeWarmUnitAnchorCover

/-! Split the physical retained roots among the home coarse cubes of the
balanced quarter probes. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry

noncomputable section

/-- The selected old roots whose phase-zero point lies in one specified
coarse cube. -/
def sparseProbeWarmCoarseOldRoots (b : Box) {m n : ℕ} (coarse : Finset (Child m))
    (k : ℕ) (R clearance : ℝ) (M : ℕ) (i : coarse) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  (sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p).filter
    (fun r ↦ canonicalPhaseZeroPosition b r p ∈ torusMeshCell b.side i.val)

theorem measurableSet_mem_sparseProbeWarmCoarseOldRoots (b : Box) {m n : ℕ} (coarse : Finset (Child m))
    (k : ℕ) (R clearance : ℝ) (M : ℕ) (i : coarse) (r : Fin b.particles) :
    MeasurableSet {p | r ∈ sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p} := by
  have hPos : Measurable (canonicalPhaseZeroPosition b r) := (measurable_pi_apply r).comp measurable_snd.fst.snd
  have h := (measurableSet_mem_sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M r).inter
    (hPos (measurableSet_torusMeshCell b.side i.val))
  convert h using 1
  ext p
  change r ∈ sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p ↔
    r ∈ sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p ∧
      canonicalPhaseZeroPosition b r p ∈ torusMeshCell b.side i.val
  exact Finset.mem_filter

theorem sparseProbeWarmCoarseOldRoots_endpointRecord (b : Box) {m n : ℕ} (coarse : Finset (Child m))
    (k : ℕ) (R clearance : ℝ) (M : ℕ) (i : coarse) (p : CanonicalLoopSample b) :
    sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i (sparseProbeEndpointRecord b p.1 p.2.1) =
      sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p := by
  rfl

/-- The home cube of any selected root is unique. Its anchors lie in
that cube's triple guard, with the required cutoff and local clearance. -/
theorem sparseProbeWarmCoarseOldRoots_spec (b : Box) {m n : ℕ} (hm : 0 < m) (coarse : Finset (Child m))
    (k : ℕ) {R clearance : ℝ} (M : ℕ) (hR : R ≤ torusMeshWidth b.side m) (i : coarse)
    (p : CanonicalLoopSample b) (r : Fin b.particles)
    (hr : r ∈ sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p) :
    halfPieces k < rootedCycleLength p.1 r ∧ ∀ d,
      sparseProbeWarmOldAnchor b k d p r ∈ sparseProbeGuard b.side i.val ∧
      (∀ x ∈ torusMeshCell b.side i.val, torusDistance b.side (sparseProbeWarmOldAnchor b k d p r) x ≤
        4 * torusMeshWidth b.side m) ∧
      (∀ j : Child n, sparseProbeWarmOldAnchor b k d p r ∈ torusMeshCell b.side j →
        localNumber (torusMeshCell b.side j) p.2.1.1 ≤ M) ∧
      ∀ j : Fin b.particles, j ≠ sparseProbeWarmAnchorLabel b k d p r →
        4 * clearance < torusDistance b.side (sparseProbeWarmOldAnchor b k d p r) (p.2.1.1 j) := by
  obtain ⟨hSelected, hHome⟩ := Finset.mem_filter.mp hr
  obtain ⟨hLong, q, _, hq, hSpec⟩ := sparseProbeWarmSelectedOldRoots_spec b coarse k M hR p r hSelected
  have hEq : q = i.val := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell b.side hm hne) hq hHome
  subst q
  refine ⟨hLong, fun d ↦ ⟨(hSpec d).1, fun x hx ↦ ?_, (hSpec d).2.2⟩⟩
  exact torusDistance_le_four_mul_of_mem_sparseProbeGuard b.side hm i.val hx (hSpec d).1

/-- Summing the old-root populations of the disjoint home cubes recovers
exactly the physical retained supply. -/
theorem sparseProbeWarmCoarseOldRoots_sum_card (b : Box) {m n : ℕ} (hm : 0 < m) (coarse : Finset (Child m))
    (k : ℕ) {R clearance : ℝ} (M : ℕ) (hR : R ≤ torusMeshWidth b.side m) (p : CanonicalLoopSample b) :
    (∑ i : coarse, ((sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p).card : ℝ≥0∞)) =
      ((sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p).card : ℝ≥0∞) := by
  classical
  let S := sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p
  simp only [sparseProbeWarmCoarseOldRoots, ← Finset.sum_boole (R := ℝ≥0∞)]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _r ∈ S, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨_, q, hq, hHome, _⟩ := sparseProbeWarmSelectedOldRoots_spec b coarse k M hR p r hr
      let i : coarse := ⟨q, hq⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact ite_eq_left hHome
      · intro j _ hne
        refine ite_eq_right fun hj ↦ ?_
        have hne' : j.val ≠ i.val := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell b.side hm hne') hj hHome
    _ = _ := by simp [S]

/-- The integrated population is unchanged when the retained roots are
assigned to their home coarse cells. -/
theorem sparseProbeWarmCoarseOldRoots_sum_lintegral_card (b : Box) {m n : ℕ}
    (hm : 0 < m) (coarse : Finset (Child m)) (k : ℕ) {R clearance : ℝ} (M : ℕ)
    (hR : R ≤ torusMeshWidth b.side m) (μ : Measure (CanonicalLoopSample b)) :
    (∑ i : coarse, ∫⁻ p, ((sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p).card : ℝ≥0∞) ∂μ) =
      ∫⁻ p, ((sparseProbeWarmSelectedOldRoots b (n := n) coarse k R clearance M p).card : ℝ≥0∞) ∂μ := by
  have hMeas (i : coarse) : Measurable (fun p ↦
      ((sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p).card : ℝ≥0∞)) := by
    convert measurable_sparseProbeFilteredRootSum (sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i)
      (measurableSet_mem_sparseProbeWarmCoarseOldRoots b coarse k R clearance M i) (fun _ _ ↦ 1)
      (fun _ ↦ measurable_const) using 1
    funext p
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hMeas i)]
  exact lintegral_congr (sparseProbeWarmCoarseOldRoots_sum_card b hm coarse k M hR)

/-- The retained root passes the relative-cell bath test whenever the
relative occupancy cap holds. Its gap already follows from physical selection. -/
theorem sparseProbeWarmCoarseOldRoots_relativeAnchorPass (b : Box) {m n : ℕ} (hm : 0 < m)
    (coarse : Finset (Child m)) (k : ℕ) {R clearance bathClear : ℝ} (M bathCap : ℕ)
    (hR : R ≤ torusMeshWidth b.side m) (hClear : bathClear ≤ 4 * clearance)
    (origin : coarse → OAI.HardSphere.GaussianPacking.Point) (i : coarse) (p : CanonicalLoopSample b) (r : Fin b.particles)
    (hr : r ∈ sparseProbeWarmCoarseOldRoots b (n := n) coarse k R clearance M i p)
    (c : SparseProbeAnchorOffset (torusMeshWidth b.side m)) (d : Fin 2)
    (hCap : ∀ i', sparseProbeWarmOldAnchor b k d p r ∈ sparseProbeRelativeAnchorCell b.side
        (torusMeshWidth b.side m) (origin i') c →
      localNumber (sparseProbeRelativeAnchorCell b.side (torusMeshWidth b.side m) (origin i') c) p.2.1.1 ≤ bathCap) :
    sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell b.side (torusMeshWidth b.side m) (origin i) c)
      {z | torusDistance b.side z.1 z.2 ≤ bathClear} bathCap p.2.1.1 (sparseProbeWarmAnchorLabel b k d p r) := by
  obtain ⟨_, hRoot⟩ := sparseProbeWarmCoarseOldRoots_spec b hm coarse k M hR i p r hr
  refine ⟨?_, fun j hj hNear ↦ ?_⟩
  · intro j hj
    exact hCap j hj
  · exact (not_le_of_gt (hClear.trans_lt ((hRoot d).2.2.2 j hj))) hNear

end
end BoseEinstein

import BoseEinstein.SparseProbeWarmCanonicalPrefixFamily
import BoseEinstein.SparseProbeWarmCanonicalBathClock

/-! Measurable charges for an actual canonical warm bath rejection. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

private theorem measurable_sparseProbeInitialRetainedBathCost_of_eligible {K Ω : Type*} [Fintype K] [MeasurableSpace Ω]
    (L : SideLength) (R : ℝ) (P : Ω → ConfigurationPath 1 L) (hP : Measurable P)
    (Q : K → Ω → ConfigurationPath 1 L) (hQ : ∀ i, Measurable (Q i))
    (eligible : Ω → K → Prop) (hEligible : ∀ j, MeasurableSet {ω | eligible ω j}) :
    Measurable (fun ω ↦ sparseProbeInitialRetainedBathCost L R (P ω) (fun i ↦ Q i ω) (eligible ω)) := by
  let C := sparseProbeBinContact L R
  let A (j : K) := {ω | eligible ω j} ∩ (fun ω ↦ (P ω, Q j ω)) ⁻¹' C
  let E := ⋃ j, A j
  have hA (j : K) : MeasurableSet (A j) := (hEligible j).inter
    ((measurableSet_sparseProbeBinContact L R).preimage (hP.prodMk (hQ j)))
  have hE : MeasurableSet E := MeasurableSet.iUnion hA
  have hMem (ω : Ω) : ω ∈ E ↔ ∃ j, eligible ω j ∧ (P ω, Q j ω) ∈ C := by
    simp only [E, A, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hEq : (fun ω ↦ sparseProbeInitialRetainedBathCost L R (P ω) (fun i ↦ Q i ω) (eligible ω)) =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext ω
    unfold sparseProbeInitialRetainedBathCost
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h, ite_eq_left ((hMem ω).mp h)]
    · rw [indicator_of_notMem h, ite_eq_right ((hMem ω).not.mp h)]
  rw [hEq]
  exact measurable_const.indicator hE

/-- The expected initial charge counts an eligible old contact once. -/
def sparseProbeWarmCanonicalPrefixContact (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (d : Fin 2) (cutoff : Time) (R : ℝ) (ω : CanonicalLoopSample b × Torus b.side) : ℝ≥0∞ :=
  ∫⁻ β, sparseProbeInitialRetainedBathCost b.side R
    (sparseProbeWarmCanonicalPrefixPath b T k r d cutoff (ω.1, ω.2, β))
    (fun h : Fin b.particles ↦ sparseProbeBathBin b T (!(decide (d = 1))) 0 cutoff h ω.1)
    (fun h ↦ sparseProbeWarmCanonicalPrefixEligible b T k r d h ω.1) ∂Bridge.law

theorem measurable_sparseProbeWarmCanonicalPrefixContact (b : Box) (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (d : Fin 2) (cutoff : Time) (R : ℝ) :
    Measurable (sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R) := by
  let Ω := (CanonicalLoopSample b × Torus b.side) × Bridge.Noise
  let P (ω : Ω) := sparseProbeWarmCanonicalPrefixPath b T k r d cutoff (ω.1.1, ω.1.2, ω.2)
  let Q (h : Fin b.particles) (ω : Ω) := sparseProbeBathBin b T (!(decide (d = 1))) 0 cutoff h ω.1.1
  let A (ω : Ω) (h : Fin b.particles) := sparseProbeWarmCanonicalPrefixEligible b T k r d h ω.1.1
  have hP : Measurable P := (measurable_sparseProbeWarmCanonicalPrefixPath b T k r d cutoff).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hQ (h : Fin b.particles) : Measurable (Q h) := (measurable_sparseProbeBathBin b T _ _ _ h).comp measurable_fst.fst
  have hA (h : Fin b.particles) : MeasurableSet {ω | A ω h} :=
    (measurableSet_sparseProbeWarmCanonicalPrefixEligible b T k r d h).preimage measurable_fst.fst
  exact (measurable_sparseProbeInitialRetainedBathCost_of_eligible b.side R P hP Q hQ A hA).lintegral_prod_right'

/-- The expected contact charge on each bulk bin, zero in the region
covered by the initial prefixes. -/
def sparseProbeWarmCanonicalBulkCharge (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) (buffer R : ℝ)
    (ω : CanonicalLoopSample b × Torus b.side) : ℝ≥0∞ :=
  if buffer < ((halfPieces k : ℝ) * (T.val⁻¹ / 2)) * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) then
    sparseProbeWarmCanonicalBinContact b T k r p j R ω
  else 0

theorem measurable_sparseProbeWarmCanonicalBulkCharge (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) (buffer R : ℝ) :
    Measurable (sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R) := by
  unfold sparseProbeWarmCanonicalBulkCharge
  split
  · exact measurable_sparseProbeWarmCanonicalBinContact b T k r p j R
  · exact measurable_const

/-- Total charge of the two initial prefixes and the remaining bulk bins. -/
def sparseProbeWarmCanonicalBathCharge (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (u buffer : ℝ) (cutoff : Time) (R : ℝ) (ω : CanonicalLoopSample b × Torus b.side) : ℝ≥0∞ :=
  (∑ d : Fin 2, sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R ω) +
    ∑ p : SparseProbeWarmCanonicalPiece k, ∑ j : Fin (sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)),
      sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R ω

theorem measurable_sparseProbeWarmCanonicalBathCharge (b : Box) (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (u buffer : ℝ) (cutoff : Time) (R : ℝ) :
    Measurable (sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R) := by
  exact (Finset.measurable_sum _ fun d _ ↦ measurable_sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R).add
    (Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R)

end
end BoseEinstein

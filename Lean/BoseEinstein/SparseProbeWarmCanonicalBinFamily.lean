import BoseEinstein.SparseProbeWarmMeasurableBinFamily
import BoseEinstein.SparseProbeWarmAnchorBathIsolation

/-! The canonical bulk proposal and its measurable contact cost, in
which old loop samples, retained labels, and new roots can all vary. -/

namespace BoseEinstein

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

/-- The address of a physical half-period piece is independent of the
current old permutation and root label. -/
abbrev SparseProbeWarmCanonicalPiece (k : ℕ) := Fin 2 × Fin (halfPieces k)

/-- The unchanged bath branch read in physical time beside this piece. -/
def sparseProbeWarmCanonicalBathBranch {k : ℕ} (p : SparseProbeWarmCanonicalPiece k) : Bool :=
  !(decide ((if p.1 = 0 then p.2.val else halfPieces k + p.2.val) % 2 ≠ 0))

/-- The normalized proposal bin for one canonical old root. The
inactive branch has no effect when summing over retained old labels. -/
def sparseProbeWarmCanonicalBinPath (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m)
    (ω : CanonicalLoopSample b × Torus b.side × Bridge.Noise) : ConfigurationPath 1 b.side :=
  if hLong : halfPieces k < rootedCycleLength ω.1.1 r then
    let s := sparseWholePeriodStitch b T k ω.1.1 r hLong
    let root := sparseWholePeriodActiveRoot b T k ω.1.1 r hLong
    let z := (s.splitRootExposed root (s.vertexRecords ω.1.2.1).2).2
    let a : SparseWarmPiece s := (p.1, p.2.cast s.pieceCount.symm)
    s.sparseWholePeriodDirectBathBinPath root z
      (fun d ↦ s.sparseWholePeriodCenteredEnd root z d ω.2.1) a j ω.2.2
  else 0

set_option maxHeartbeats 1300000 in
theorem measurable_sparseProbeWarmCanonicalBinPath (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) :
    Measurable (sparseProbeWarmCanonicalBinPath b T k r p j) := by
  let A := Equiv.Perm (Fin b.particles)
  let B := LoopPathSample b × Torus b.side × Bridge.Noise
  let F (ω : A × B) := sparseProbeWarmCanonicalBinPath b T k r p j ((ω.1, ω.2.1), ω.2.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro σ
    by_cases hLong : halfPieces k < rootedCycleLength σ r
    · let s := sparseWholePeriodStitch b T k σ r hLong
      let root := sparseWholePeriodActiveRoot b T k σ r hLong
      let Z (ω : B) := (s.splitRootExposed root (s.vertexRecords ω.1.1).2).2
      let a : SparseWarmPiece s := (p.1, p.2.cast s.pieceCount.symm)
      have hZ : Measurable Z := (s.splitRootExposed root).measurable.snd.comp
        (s.vertexRecords.measurable.snd.comp measurable_fst.fst)
      have hBin := (s.measurable_sparseWholePeriodDirectBathBinPath_centered_joint root a j).comp
        (hZ.prodMk (measurable_snd : Measurable (Prod.snd : B → Torus b.side × Bridge.Noise)))
      simpa only [F, sparseProbeWarmCanonicalBinPath, hLong, dite_true, Function.comp_def, Z, s, root, a] using hBin
    · simp only [F, sparseProbeWarmCanonicalBinPath, hLong, dite_false]
      exact measurable_const
  let G (ω : CanonicalLoopSample b × Torus b.side × Bridge.Noise) : A × B := (ω.1.1, ω.1.2, ω.2)
  have hG : Measurable G := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact hF.comp hG

/-- Expected old-bath contacts of the actual normalized proposal bin. -/
def sparseProbeWarmCanonicalBinContact (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) (R : ℝ)
    (ω : CanonicalLoopSample b × Torus b.side) : ℝ≥0∞ :=
  ∫⁻ β, ∑ h : Fin b.particles, (sparseProbeBinContact b.side R).indicator 1
    (sparseProbeWarmCanonicalBinPath b T k r p j (ω.1, ω.2, β),
      sparseProbeBathBin b T (sparseProbeWarmCanonicalBathBranch p) (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshBathSuffix j) h ω.1) ∂Bridge.law

theorem measurable_sparseProbeWarmCanonicalBinContact (b : Box) (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (p : SparseProbeWarmCanonicalPiece k) {m : ℕ} (j : Fin m) (R : ℝ) :
    Measurable (sparseProbeWarmCanonicalBinContact b T k r p j R) := by
  let Ω := (CanonicalLoopSample b × Torus b.side) × Bridge.Noise
  have hP : Measurable (fun ω : Ω ↦ sparseProbeWarmCanonicalBinPath b T k r p j (ω.1.1, ω.1.2, ω.2)) :=
    (measurable_sparseProbeWarmCanonicalBinPath b T k r p j).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hF (h : Fin b.particles) : Measurable (fun ω : Ω ↦ (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞))
      (sparseProbeWarmCanonicalBinPath b T k r p j (ω.1.1, ω.1.2, ω.2),
        sparseProbeBathBin b T (sparseProbeWarmCanonicalBathBranch p) (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) h ω.1.1)) := by
    let C := sparseProbeBinContact b.side R
    let f : ConfigurationPath 1 b.side × ConfigurationPath 1 b.side → ℝ≥0∞ := C.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)
    have hOld : Measurable (fun ω : Ω ↦ sparseProbeBathBin b T (sparseProbeWarmCanonicalBathBranch p)
      (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) h ω.1.1) :=
      (measurable_sparseProbeBathBin b T (sparseProbeWarmCanonicalBathBranch p)
        (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) h).comp measurable_fst.fst
    exact hf.comp (hP.prodMk hOld)
  exact (Finset.measurable_sum _ (fun h _ ↦ hF h)).lintegral_prod_right'

end
end BoseEinstein

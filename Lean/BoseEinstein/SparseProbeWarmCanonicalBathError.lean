import BoseEinstein.SparseProbeWarmCanonicalBathCharge
import BoseEinstein.SparseProbeWarmBathSplitMean

/-! Relate the measurable canonical charges to the exact bath mass
in the warm survival comparison. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

/-- The physical bath mass subtracted from the uniform-root direct
proposal, with the exterior frozen at the actual old sample. -/
def sparseProbeWarmCanonicalBathError (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (r : Fin b.particles) (D : Set (Torus b.side)) (R : ℝ) : ℝ≥0∞ :=
  if hLong : halfPieces k < rootedCycleLength old.1 r then
    let s := sparseWholePeriodStitch b T k old.1 r hLong
    let root := sparseWholePeriodActiveRoot b T k old.1 r hLong
    let z := (s.splitRootExposed root (s.vertexRecords old.2.1).2).2
    let ξ := (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2
    let y := s.sparseWholePeriodCenteredEnd root z
    let P := s.sparseWholePeriodDirectSample root z ξ (y 0) (y 1)
    staticProbeRootDirectProposal b D (P ⁻¹' s.sparseWholePeriodBathBad R)
  else 0

set_option maxHeartbeats 2300000 in
/-- The exact warm bath error is bounded by the integral of the
canonical charges on the same physical probe region. -/
theorem sparseProbeWarmCanonicalBathError_le_charge (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (r : Fin b.particles) (D : Set (Torus b.side)) (R : ℝ)
    {u buffer : ℝ} (hu : 0 < u) (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ))
    (hMesh : 4 * u ^ 2 ≤ T.val⁻¹ / 2) (hBuffer : buffer < T.val⁻¹ / 2)
    (hCutTime : buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ)) :
    sparseProbeWarmCanonicalBathError b T k old r D R ≤
      ∫⁻ x in D, sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R (old, x) := by
  by_cases hLong : halfPieces k < rootedCycleLength old.1 r
  · let s := sparseWholePeriodStitch b T k old.1 r hLong
    let root := sparseWholePeriodActiveRoot b T k old.1 r hLong
    let z := (s.splitRootExposed root (s.vertexRecords old.2.1).2).2
    let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
    let e : SparseProbeWarmCanonicalPiece k ≃ SparseWarmPiece s := Equiv.prodCongr (Equiv.refl _) (finCongr s.pieceCount.symm)
    have h := sparseWholePeriodDirectBathBad_integrated_le_prefix_add_bulk b T k old r hLong hu cutoff hCutoff R
      hMesh hBuffer hCutTime z D
    simp only [sparseProbeWarmCanonicalBathError, hLong, dite_true]
    refine h.trans_eq (lintegral_congr fun x ↦ ?_)
    let y (d : Fin 2) := s.sparseWholePeriodCenteredEnd root z d x
    have hInitial (d : Fin 2) :
        (∫⁻ β, s.sparseWholePeriodDirectBathPrefixCost root T old z y R cutoff d β ∂Bridge.law) =
          sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R (old, x) := by
      simp only [sparseProbeWarmCanonicalPrefixContact, sparseProbeWarmCanonicalPrefixPath,
        sparseWholePeriodDirectBathPrefixCost, sparseProbeWarmCanonicalPrefixEligible, hLong, dite_true]
      rfl
    have hBulk (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) :
        (∫⁻ β, s.sparseWholePeriodDirectBathBulkCost root T old z y R buffer (e p) j β ∂Bridge.law) =
          sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R (old, x) := by
      have hτ : s.armDuration.val = (halfPieces k : ℝ) * (T.val⁻¹ / 2) := s.armDuration_val
      have hStart : s.sparseWholePeriodDirectBathBinStart root (e p) j =
          ((halfPieces k : ℝ) * (T.val⁻¹ / 2)) * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) := by
        unfold sparseWholePeriodDirectBathBinStart
        change s.armDuration.val * (s.sparseWholePeriodAnchorBinStart (sparseRootArmIndex s root p.1)
          (p.2.cast s.pieceCount.symm) (if (sparseWarmPieceSlot s root (p.1, p.2.cast s.pieceCount.symm)).1 then
            j.rev else j) : ℝ) = _
        rw [hτ, s.sparseWholePeriod_warmCanonicalBathBinStart_eq root p j]
      have hPhase : (!(sparseWarmPieceSlot s root (e p)).1) = sparseProbeWarmCanonicalBathBranch p :=
        s.sparseWholePeriod_warmCanonicalBathBranch_eq root p
      simp only [sparseWholePeriodDirectBathBulkCost, sparseProbeWarmCanonicalBulkCharge, hStart]
      split
      · simp only [sparseProbeWarmCanonicalBinContact, sparseProbeWarmCanonicalBinPath, hLong, dite_true, hPhase]
        rfl
      · rw [lintegral_const, zero_mul]
    let F (q : SparseWarmPiece s) := ∑ j : Fin m,
      ∫⁻ β, s.sparseWholePeriodDirectBathBulkCost root T old z y R buffer q j β ∂Bridge.law
    have hSum : (∑ q, F q) = ∑ p : SparseProbeWarmCanonicalPiece k, ∑ j : Fin m,
        sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R (old, x) := by
      calc
        _ = ∑ p, F (e p) := (e.sum_comp F).symm
        _ = _ := Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ hBulk p j
    change ((∑ d : Fin 2, ∫⁻ β, s.sparseWholePeriodDirectBathPrefixCost root T old z y R cutoff d β ∂Bridge.law) +
      ∑ q, F q) = sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R (old, x)
    unfold sparseProbeWarmCanonicalBathCharge
    simp_rw [hInitial, hSum]
    rfl
  · simp only [sparseProbeWarmCanonicalBathError, hLong, dite_false]
    exact bot_le

end
end BoseEinstein

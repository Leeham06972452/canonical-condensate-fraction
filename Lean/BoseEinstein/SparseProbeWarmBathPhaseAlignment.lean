import BoseEinstein.SparseProbeWarmBathBudget
import BoseEinstein.SparseProbeWarmSelfContactUnion
import BoseEinstein.SparseProbeWarmDirectRejectionDecomposition

/-! Align the exact unchanged canonical bath pieces to the reconstructed
new arm bins, taking both clock reversals into account. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

noncomputable section

open private sparseWarmPieceSlot SparseWarmPiece mem_range_sparseWarmPieceSlot
  from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

private theorem sparseProbe_uniformPhaseMesh_measurable_suffix {m : ℕ} (j : Fin m) :
    ∃ d : Time,
      ∀ q : Time, suffixTime (sparseProbePhaseMeshTime m j.castSucc) (prefixTime d q) =
        sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
          (sparseProbePhaseMeshTime_le j) q := by
  let a := sparseProbePhaseMeshTime m j.castSucc
  let t := sparseProbePhaseMeshTime m j.succ
  have ham : (a : ℝ) < 1 := by
    change (j.val : ℝ) / (m : ℝ) < 1
    exact (div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast j.isLt)
  let d : Time := ⟨((t : ℝ) - (a : ℝ)) / (1 - (a : ℝ)),
    div_nonneg (sub_nonneg.mpr (sparseProbePhaseMeshTime_le j)) (sub_nonneg.mpr a.property.2),
      (div_le_one (sub_pos.mpr ham)).mpr (by linarith only [t.property.2])⟩
  have hD : (1 - (a : ℝ)) * (d : ℝ) = (t : ℝ) - (a : ℝ) := by
    dsimp only [d]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr ham).ne']
  refine ⟨d, fun q ↦ Subtype.ext ?_⟩
  change (a : ℝ) + (1 - (a : ℝ)) * ((d : ℝ) * (q : ℝ)) =
    (1 - (q : ℝ)) * (a : ℝ) + (q : ℝ) * (t : ℝ)
  rw [← mul_assoc, hD]
  ring

/-- Every phase mesh bin admits an exact bath time parameter. -/
def sparseProbePhaseMeshBathSuffix {m : ℕ} (j : Fin m) : Time :=
  Classical.choose (sparseProbe_uniformPhaseMesh_measurable_suffix j)

theorem sparseProbePhaseMeshBathSuffix_apply {m : ℕ} (j : Fin m) (q : Time) :
    suffixTime (sparseProbePhaseMeshTime m j.castSucc) (prefixTime (sparseProbePhaseMeshBathSuffix j) q) =
      sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
        (sparseProbePhaseMeshTime_le j) q :=
  Classical.choose_spec (sparseProbe_uniformPhaseMesh_measurable_suffix j) q

theorem sparseProbeBathBin_uniformPhase_apply (b : Box) (T : Temperature) (branch : Bool)
    {m : ℕ} (j : Fin m) (i : Fin b.particles) (p : CanonicalLoopSample b) (q : Time) :
    sparseProbeBathBin b T branch (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) i p q 0 =
      canonicalLoopHalfPath b T branch p
        (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
          (sparseProbePhaseMeshTime_le j) q) i := by
  change canonicalLoopHalfPath b T branch p
    (suffixTime (sparseProbePhaseMeshTime m j.castSucc) (prefixTime (sparseProbePhaseMeshBathSuffix j) q)) i = _
  rw [sparseProbePhaseMeshBathSuffix_apply]

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem sparseWholePeriod_reconstruct_exteriorPiece (p : s.PriorSample) (e : s.Exterior) :
    (s.reconstruct p).2 e.val = p.2.1 e := by
  let R := (s.reconstruct p).2
  have h := s.pathRecords.apply_symm_apply ((fun a ↦ (s.cutArm (p.2.2 a)).2), p.2.1)
  have hRead := congrArg (fun z : s.PieceArray × s.ExteriorArray ↦ z.2 e) h
  change (splitPi s.edgeIndex R).2 e = p.2.1 e at hRead
  rw [splitPi_snd_apply, s.edgeIndex_exterior] at hRead
  exact hRead

/-- Chronological time on an old physical slot when its bath half is
read in the original canonical direction. -/
def sparseProbeWarmBathChronologicalTime (phase : Bool) (q : Time) : Time :=
  if phase then reverseTime q else q

theorem sparseProbeWarmBathChronologicalTime_involutive (phase : Bool) :
    Function.Involutive (sparseProbeWarmBathChronologicalTime phase) := by
  intro q
  cases phase <;> simp only [sparseProbeWarmBathChronologicalTime, Bool.false_eq_true, ite_false, ite_true,
    reverseTime_reverse]

/-- The physical exterior slot is the corresponding old canonical
bath path, with the incoming half reversed. -/
theorem fixedTwoCutChronologicalPaths_oldBath (b : Box) (T : Temperature)
    (p : CanonicalLoopSample b) (q : Bool × Fin b.particles) (t : Time) :
    (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2).2 q
      (sparseProbeWarmBathChronologicalTime q.1 t) 0 =
        canonicalLoopHalfPath b T (!q.1) p t q.2 := by
  rcases p with ⟨σ, p⟩
  rcases q with ⟨phase, i⟩
  cases phase
  · exact fixedTwoCutChronologicalPaths_refl_slot b _ σ p false i t 0
  · have h := fixedTwoCutChronologicalPaths_refl_slot b (sparseWholePeriodHalfTime T) σ p true i (reverseTime t) 0
    change (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) σ p).2 (true, i)
      (reverseTime t) 0 = loopBranchPath b (sparseWholePeriodHalfTime T).val p.1 p.2.1 t i
    simpa only [sparseProbeWarmBathChronologicalTime, ite_true, reverseTime_reverse] using h

/-- If the exterior record is drawn from the old full path, its
reconstructed slot reads exactly the normalized canonical bath bin. -/
theorem sparseWholePeriod_reconstruct_oldBathBin (T : Temperature) (old : CanonicalLoopSample b)
    (p : s.PriorSample)
    (hOld : p.2.1 = (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2)
    (e : s.Exterior) {m : ℕ} (j : Fin m) (q : Time) :
    (s.reconstruct p).2 e.val
      (sparseProbeWarmBathChronologicalTime e.val.1 (sparseProbeBridgeBinTime
        (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
        (sparseProbePhaseMeshTime_le j) q)) 0 =
    sparseProbeBathBin b T (!e.val.1) (sparseProbePhaseMeshTime m j.castSucc)
      (sparseProbePhaseMeshBathSuffix j) e.val.2 old q 0 := by
  rw [s.sparseWholePeriod_reconstruct_exteriorPiece, hOld]
  change (splitPi s.edgeIndex (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
    (Equiv.refl _) old.1 old.2).2).2 e _ 0 = _
  rw [splitPi_snd_apply, s.edgeIndex_exterior, fixedTwoCutChronologicalPaths_oldBath,
    sparseProbeBathBin_uniformPhase_apply]

/-- Exact continuous live-to-bath contact coverage by the canonical
physical bins. -/
theorem sparseWholePeriodBathBad_iff_exists_bin [Subsingleton s.Active] (root : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b) (p : s.PriorSample)
    (hOld : p.2.1 = (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
      (Equiv.refl _) old.1 old.2).2).2) (r : ℝ) {m : ℕ} (hm : 0 < m) :
    p ∈ s.sparseWholePeriodBathBad r ↔
      ∃ h : SparseWarmPiece s, ∃ e : s.Exterior, (sparseWarmPieceSlot s root h).1 = e.val.1 ∧
      ∃ j : Fin m, ∃ q : Time, torusDistance b.side
        ((s.reconstruct p).2 (sparseWarmPieceSlot s root h)
          (sparseProbeWarmBathChronologicalTime e.val.1 (sparseProbeBridgeBinTime
            (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
            (sparseProbePhaseMeshTime_le j) q)) 0)
        (sparseProbeBathBin b T (!e.val.1) (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) e.val.2 old q 0) ≤ r := by
  constructor
  · rintro ⟨h, e, hPhase, hh, he, time, hHit⟩
    obtain ⟨p₀, rfl⟩ := (mem_range_sparseWarmPieceSlot s root h).mpr hh
    let E : s.Exterior := ⟨e, he⟩
    obtain ⟨j, q, hTime⟩ := exists_sparseProbePhaseMeshTime_bin hm (sparseProbeWarmBathChronologicalTime e.1 time)
    refine ⟨p₀, E, hPhase, j, q, ?_⟩
    rw [← s.sparseWholePeriod_reconstruct_oldBathBin T old p hOld E j q, hTime]
    simpa only [E, sparseProbeWarmBathChronologicalTime_involutive e.1 time] using hHit
  · rintro ⟨h, e, hPhase, j, q, hHit⟩
    refine ⟨sparseWarmPieceSlot s root h, e.val, hPhase,
      (mem_range_sparseWarmPieceSlot s root _).mp ⟨h, rfl⟩, e.property,
      sparseProbeWarmBathChronologicalTime e.val.1 (sparseProbeBridgeBinTime
        (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
        (sparseProbePhaseMeshTime_le j) q), ?_⟩
    rw [s.sparseWholePeriod_reconstruct_oldBathBin T old p hOld e j q]
    exact hHit

end OpenArmWholePeriodStitch
end
end BoseEinstein

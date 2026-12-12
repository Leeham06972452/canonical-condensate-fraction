import BoseEinstein.SparseProbeWarmAnchorPrefix

/-! The early microscopic contact bins fit inside one initial prefix. -/

namespace BoseEinstein

open MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseProbeBridgeBinTime_bounds from BoseEinstein.SparseProbeBridgeBinIndependentPaths

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Before one half-period elapses in anchor time, the current bin
must be in the piece adjacent to the corresponding outer pin. -/
theorem sparseWholePeriodAnchorBin_early_piece [Subsingleton s.Active] (root : s.Active)
    (d : Fin 2) (i : Fin (s.lengths.length + 1)) {m : ℕ} (j : Fin m) {buffer : ℝ}
    (hBuffer : buffer < s.halfTime.val)
    (hStart : s.armDuration.val *
      (s.sparseWholePeriodAnchorBinStart (sparseRootArmIndex s root d) i j : ℝ) ≤ buffer) :
    (d, i) = s.sparseWholePeriodAnchorPiece d := by
  let n := (halfPieces k : ℝ)
  have hn : n ≠ 0 := by unfold n halfPieces; positivity
  have hTime : s.armDuration.val = n * s.halfTime.val := s.armDuration_val
  have hLen : (s.lengths.length : ℝ) + 1 = n := by
    change (s.lengths.length : ℝ) + 1 = (halfPieces k : ℝ)
    exact_mod_cast s.pieceCount
  unfold sparseWholePeriodAnchorBinStart at hStart
  rw [s.sparseWholePeriodAnchorPieceTime_val, hTime] at hStart
  fin_cases d
  · let q := sparseProbePhaseMeshTime m j.castSucc
    change n * s.halfTime.val * (((i.val : ℝ) + (q : ℝ)) / n) ≤ buffer at hStart
    rw [show n * s.halfTime.val * (((i.val : ℝ) + (q : ℝ)) / n) =
      s.halfTime.val * ((i.val : ℝ) + (q : ℝ)) by field_simp] at hStart
    have hZero : i.val = 0 := by
      by_contra hNe
      have hI : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      have hBound := mul_le_mul_of_nonneg_left (show 1 ≤ (i.val : ℝ) + (q : ℝ) by
        linarith only [hI, q.property.1]) s.halfTime.property.le
      linarith only [hBound, hStart, hBuffer]
    exact Prod.ext rfl (Fin.ext (by simpa [sparseWholePeriodAnchorPiece] using hZero))
  · let q := sparseProbePhaseMeshTime m j.succ
    change n * s.halfTime.val * (1 - ((i.val : ℝ) + (q : ℝ)) / n) ≤ buffer at hStart
    rw [show n * s.halfTime.val * (1 - ((i.val : ℝ) + (q : ℝ)) / n) =
      s.halfTime.val * (n - (i.val : ℝ) - (q : ℝ)) by field_simp; ring] at hStart
    have hLast : i.val = s.lengths.length := by
      by_contra hNe
      have hI : (i.val : ℝ) + 1 ≤ s.lengths.length := by
        exact_mod_cast (show i.val + 1 ≤ s.lengths.length by have := i.isLt; omega)
      have hBound := mul_le_mul_of_nonneg_left (show 1 ≤ n - (i.val : ℝ) - (q : ℝ) by
        linarith only [hI, q.property.2, hLen]) s.halfTime.property.le
      linarith only [hBound, hStart, hBuffer]
    exact Prod.ext rfl (Fin.ext (by simpa [sparseWholePeriodAnchorPiece] using hLast))

end OpenArmWholePeriodStitch

set_option maxHeartbeats 1200000 in
/-- A measured early-bin contact is covered by one actual initial
prefix per arm, with the same eligible old bath label. -/
theorem sparseWholePeriodDirectEarlyBathBin_contact_prefix (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) {u buffer : ℝ} (hu : 0 < u)
    (cutoff : Time) (hCutoff : 0 < (cutoff : ℝ)) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
    4 * u ^ 2 ≤ s.halfTime.val → buffer < s.halfTime.val →
    buffer + u ^ 2 ≤ s.halfTime.val * (cutoff : ℝ) →
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise)
      (p : SparseWarmPiece s) (j : Fin m) (i : Fin b.particles),
    let phase := (sparseWarmPieceSlot s a p).1
    let j' := if phase then j.rev else j
    s.armDuration.val * (s.sparseWholePeriodAnchorBinStart (sparseRootArmIndex s a p.1) p.2 j' : ℝ) ≤ buffer →
    (s.sparseWholePeriodDirectBathBinPath a z y p j (sparseWarmDirectNoise β p.1),
      sparseProbeBathBin b T (!phase) (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshBathSuffix j) i old) ∈ sparseProbeBinContact b.side R →
    (configurationPrefix 1 b.side (sparseProbeWarmAnchorPrefixTime k cutoff)
      (openArmPinnedSamplePath b.side s.armDuration.val
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor a z (p.1 = 0)), y p.1, sparseWarmDirectNoise β p.1)),
      sparseProbeBathBin b T (!(decide (p.1 = 1))) 0 cutoff i old) ∈ sparseProbeBinContact b.side R := by
  intro s a m hMesh hBuffer hCutTime z y β p j i phase j' hStart hContact
  obtain ⟨q, hHit⟩ := hContact
  let ξ := (s.pathRecords (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T)
    (Equiv.refl _) old.1 old.2).2).2
  let t := sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc)
    (sparseProbePhaseMeshTime m j.succ) (sparseProbePhaseMeshTime_le j) q
  let g := sparseRootArmIndex s a p.1
  have hPiece : p = s.sparseWholePeriodAnchorPiece p.1 :=
    s.sparseWholePeriodAnchorBin_early_piece a p.1 p.2 j' hBuffer hStart
  have hPhase : phase = decide (p.1 = 1) := by
    change (sparseWarmPieceSlot s a p).1 = _
    rw [hPiece, sparseWholePeriod_anchorPiece_slot b T k old root hLong p.1]
    rfl
  have hEnd := s.sparseWholePeriodAnchorBin_before_buffer_covered g p.2 hu hMesh j' hStart
  have hTime : s.armDuration.val *
      (s.sparseWholePeriodAnchorPieceTime g p.2 (sparseProbeWarmBathChronologicalTime phase t) : ℝ) ≤ buffer + u ^ 2 := by
    rw [s.sparseWholePeriodAnchorBin_alignedBathTime g p.2 phase j q]
    exact (mul_le_mul_of_nonneg_left (sparseProbeBridgeBinTime_bounds _ _ (s.sparseWholePeriodAnchorBin_le g p.2 j') _).2
      s.armDuration.property.le).trans hEnd
  have hp₂ : p.2 = (s.sparseWholePeriodAnchorPiece p.1).2 := congrArg Prod.snd hPiece
  rw [hp₂, hPhase, sparseWholePeriod_anchorPieceTime_chronological b T k old root hLong p.1 t] at hTime
  have hScale : s.armDuration.val * (sparseProbeWarmAnchorPrefixTime k t : ℝ) = s.halfTime.val * (t : ℝ) := by
    rw [s.armDuration_val]
    change (halfPieces k : ℝ) * s.halfTime.val * ((t : ℝ) / (halfPieces k : ℝ)) = _
    have hN : (halfPieces k : ℝ) ≠ 0 := by unfold halfPieces; positivity
    field_simp
  rw [hScale] at hTime
  have ht : (t : ℝ) ≤ (cutoff : ℝ) := le_of_mul_le_mul_left (hTime.trans hCutTime) s.halfTime.property
  refine sparseWholePeriodDirectAnchorBath_contact_prefix b T k old root hLong p.1 cutoff t hCutoff ht i R z ξ 0 y β ?_
  rw [← s.sparseWholePeriodDirectSampleBathBin_read a z ξ 0 y β p j q,
    sparseProbeBathBin_uniformPhase_apply] at hHit
  change torusDistance b.side
    ((s.reconstruct (s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (0, β))).2
      (sparseWarmPieceSlot s a p) (sparseProbeWarmBathChronologicalTime phase t) 0)
    (canonicalLoopHalfPath b T (!phase) old t i) ≤ R at hHit
  rw [hPhase, hPiece] at hHit
  exact hHit

end
end BoseEinstein

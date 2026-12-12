import BoseEinstein.SparseProbeWarmAnchorBathGap
import BoseEinstein.SparseProbeWarmInitialProposalTail

/-! Read the initial portion of both warm arms on the same physical
prefix as their old canonical bath. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise sparseWholePeriodDirectArms_apply
  from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

private theorem one_le_halfPieces_cast (k : ℕ) : (1 : ℝ) ≤ halfPieces k := by
  unfold halfPieces
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) k]

/-- A fraction of one physical half-period, in the normalization of
the full replacement arm. -/
def sparseProbeWarmAnchorPrefixTime (k : ℕ) (q : Time) : Time :=
  ⟨(q : ℝ) / (halfPieces k : ℝ), div_nonneg q.property.1 (by positivity),
    (div_le_one (zero_lt_one.trans_le (one_le_halfPieces_cast k))).mpr
      (q.property.2.trans (one_le_halfPieces_cast k))⟩

/-- Both initial canonical bath halves run forward from their common
midpoint cut. The proposal's anchor clock there is the same elapsed time. -/
theorem sparseWholePeriod_anchorPieceTime_chronological (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2) (q : Time) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    s.sparseWholePeriodAnchorPieceTime (sparseRootArmIndex s a d) (s.sparseWholePeriodAnchorPiece d).2
      (sparseProbeWarmBathChronologicalTime (decide (d = 1)) q) = sparseProbeWarmAnchorPrefixTime k q := by
  intro s a
  apply Subtype.ext
  rw [s.sparseWholePeriodAnchorPieceTime_val]
  fin_cases d
  · have ha : (sparseRootArmIndex s a 0).2 = true := rfl
    have hPiece : ((s.sparseWholePeriodAnchorPiece 0).2 : ℕ) = 0 := by
      simp [sparseWholePeriodAnchorPiece]
    change (if (sparseRootArmIndex s a 0).2 then
      (((s.sparseWholePeriodAnchorPiece 0).2.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)
      else 1 - (((s.sparseWholePeriodAnchorPiece 0).2.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)) =
      (q : ℝ) / (halfPieces k : ℝ)
    rw [ha, hPiece, Nat.cast_zero, zero_add, ite_eq_left (rfl : true = true)]
  · change 1 - ((s.lengths.length : ℝ) + (1 - (q : ℝ))) / (halfPieces k : ℝ) =
      (q : ℝ) / (halfPieces k : ℝ)
    have hN : (halfPieces k : ℝ) ≠ 0 := (zero_lt_one.trans_le (one_le_halfPieces_cast k)).ne'
    have hLen : (s.lengths.length : ℝ) + 1 = (halfPieces k : ℝ) := by exact_mod_cast s.pieceCount
    field_simp
    linarith only [hLen]

/-- The reconstructed new arm on the outer half-piece is precisely
the pinned new trajectory run on the normalized initial clock. -/
theorem sparseWholePeriodDirectSample_anchor_read (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2) (q : Time) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
      (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise),
    (s.reconstruct (s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
      (sparseWarmPieceSlot s a (s.sparseWholePeriodAnchorPiece d))
      (sparseProbeWarmBathChronologicalTime (decide (d = 1)) q) 0 =
    openArmPinnedSamplePath b.side s.armDuration.val
      (localTorusPositionLift b.side (s.sparseWholePeriodAnchor a z (d = 0)), y d, sparseWarmDirectNoise β d)
      (sparseProbeWarmAnchorPrefixTime k q) 0 := by
  intro s a z ξ x y β
  let p := s.sparseWholePeriodAnchorPiece d
  let a₀ := sparseRootArmIndex s a d
  let t := sparseProbeWarmBathChronologicalTime (decide (d = 1)) q
  change (s.reconstruct (s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
    (s.edgeIndex (.inl (a₀, p.2))) t 0 = _
  rw [s.sparseWholePeriod_reconstruct_armPiece]
  change s.sparseWholePeriodDirectArms a z (y 0) (y 1) β a₀
    (openArmChainPieceTime s.halfTime s.lengths p.2 t) 0 = _
  rw [sparseWholePeriodDirectArms_apply s a z y β d, s.sparseWholePeriod_directArm_piece]
  rw [sparseWholePeriod_anchorPieceTime_chronological b T k old root hLong d q]
  have ha : a₀.2 = decide (d = 0) := by fin_cases d <;> rfl
  rw [ha]

/-- All contacts on the anchor half-piece before the chosen cutoff are
contacts of one common prefix. The old path starts at the midpoint. -/
theorem sparseWholePeriodDirectAnchorBath_contact_prefix (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2)
    (cutoff q : Time) (hCutoff : 0 < (cutoff : ℝ)) (hq : q ≤ cutoff) (i : Fin b.particles) (R : ℝ) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    ∀ (z : s.RootRemovedExposed a → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
      (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise),
    torusDistance b.side
      ((s.reconstruct (s.sparseWholePeriodDirectSample a z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
        (sparseWarmPieceSlot s a (s.sparseWholePeriodAnchorPiece d))
        (sparseProbeWarmBathChronologicalTime (decide (d = 1)) q) 0)
      (canonicalLoopHalfPath b T (!(decide (d = 1))) old q i) ≤ R →
    (configurationPrefix 1 b.side (sparseProbeWarmAnchorPrefixTime k cutoff)
      (openArmPinnedSamplePath b.side s.armDuration.val
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor a z (d = 0)), y d, sparseWarmDirectNoise β d)),
      sparseProbeBathBin b T (!(decide (d = 1))) 0 cutoff i old) ∈ sparseProbeBinContact b.side R := by
  intro s a z ξ x y β hHit
  let t : Time := ⟨(q : ℝ) / (cutoff : ℝ), div_nonneg q.property.1 hCutoff.le,
    (div_le_one hCutoff).mpr hq⟩
  have hOld : suffixTime 0 (prefixTime cutoff t) = q := by
    apply Subtype.ext
    change (0 : ℝ) + (1 - 0) * ((cutoff : ℝ) * ((q : ℝ) / (cutoff : ℝ))) = (q : ℝ)
    field_simp
    ring
  have hNew : prefixTime (sparseProbeWarmAnchorPrefixTime k cutoff) t = sparseProbeWarmAnchorPrefixTime k q := by
    apply Subtype.ext
    change (cutoff : ℝ) / (halfPieces k : ℝ) * ((q : ℝ) / (cutoff : ℝ)) = (q : ℝ) / (halfPieces k : ℝ)
    field_simp
  refine ⟨t, ?_⟩
  change torusDistance b.side
    (openArmPinnedSamplePath b.side s.armDuration.val
      (localTorusPositionLift b.side (s.sparseWholePeriodAnchor a z (d = 0)), y d, sparseWarmDirectNoise β d)
      (prefixTime (sparseProbeWarmAnchorPrefixTime k cutoff) t) 0)
    (canonicalLoopHalfPath b T (!(decide (d = 1))) old (suffixTime 0 (prefixTime cutoff t)) i) ≤ R
  rw [hNew, hOld]
  rw [sparseWholePeriodDirectSample_anchor_read b T k old root hLong d q z ξ x y β] at hHit
  exact hHit

end
end BoseEinstein

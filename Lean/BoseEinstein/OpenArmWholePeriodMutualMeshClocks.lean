import BoseEinstein.OpenArmWholePeriodPairDeficits
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry

/-! A volume-independent clock index for whole-period pair contacts. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MarkedSegment OpenArmFreezeContext OAI.HardSphere.Wiener
open scoped Classical

open private wholeInterval comparisonLeft comparisonRight comparison_owners_of_mem from BoseEinstein.OpenArmWholePeriodPairDeficits
open private freezePieceOwner from BoseEinstein.OpenArmWholePeriodFreezeSlices

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Orientation and elementary piece number determine the local clock. -/
abbrev MutualMeshClockTag := Bool × Fin (s.lengths.length + 1)

def mutualMeshClock (i : s.MutualMeshClockTag) (u : Time) : Time :=
  let q := openArmChainPieceTime s.halfTime s.lengths i.2 u
  if i.1 then q else reverseTime q

/-- The physical elapsed time of any piece clock is affine, with slope the
positive half-period duration up to reversal. -/
theorem mutualMeshClock_elapsed (i : s.MutualMeshClockTag) (q : Time) :
    s.armDuration.val * (s.mutualMeshClock i q : ℝ) =
      if i.1 then ((i.2.val : ℝ) + (q : ℝ)) * s.halfTime.val
      else s.armDuration.val - ((i.2.val : ℝ) + (q : ℝ)) * s.halfTime.val := by
  have h := openArmChainPieceTime_physical s.halfTime s.lengths i.2 q
  have h' : openArmChainPieceElapsed s.halfTime s.lengths i.2 q =
      ((i.2.val : ℝ) + (q : ℝ)) * s.halfTime.val :=
    openArmChainPieceElapsed_replicate s.halfTime (halfPieces k - 1) i.2 q
  change s.armDuration.val * (openArmChainPieceTime s.halfTime s.lengths i.2 q : ℝ) = _ at h
  rw [h'] at h
  unfold mutualMeshClock
  split
  · exact h
  · change s.armDuration.val * (1 - (openArmChainPieceTime s.halfTime s.lengths i.2 q : ℝ)) = _
    rw [mul_sub, mul_one, h]

theorem mutualMeshClock_physical_abs_sub (i : s.MutualMeshClockTag) (p q : Time) :
    s.armDuration.val * |(s.mutualMeshClock i p : ℝ) - (s.mutualMeshClock i q : ℝ)| =
      s.halfTime.val * |(p : ℝ) - (q : ℝ)| := by
  rw [← abs_of_pos s.armDuration.property, ← abs_mul, mul_sub, s.mutualMeshClock_elapsed, s.mutualMeshClock_elapsed]
  split_ifs
  · rw [show ((i.2.val : ℝ) + (p : ℝ)) * s.halfTime.val - ((i.2.val : ℝ) + (q : ℝ)) * s.halfTime.val =
        s.halfTime.val * ((p : ℝ) - (q : ℝ)) by ring, abs_mul, abs_of_pos s.halfTime.property]
  · rw [show (s.armDuration.val - ((i.2.val : ℝ) + (p : ℝ)) * s.halfTime.val) -
        (s.armDuration.val - ((i.2.val : ℝ) + (q : ℝ)) * s.halfTime.val) =
        s.halfTime.val * ((q : ℝ) - (p : ℝ)) by ring, abs_mul, abs_of_pos s.halfTime.property, abs_sub_comm]

def mutualMeshClockInterval (i : s.MutualMeshClockTag) : Set ℝ :=
  let j := if i.1 then i.2 else i.2.rev
  Icc ((j.val : ℝ) * s.halfTime.val) (((j.val : ℝ) + 1) * s.halfTime.val)

theorem mutualMeshClockInterval_mem (i : s.MutualMeshClockTag) : s.mutualMeshClockInterval i ∈ s.physicalFreezeElementaryIntervals :=
  Finset.mem_image.mpr ⟨if i.1 then i.2 else i.2.rev, Finset.mem_univ _, rfl⟩

theorem mutualMeshClock_elapsed_mem (i : s.MutualMeshClockTag) (q : Time) :
    s.armDuration.val * (s.mutualMeshClock i q : ℝ) ∈ s.mutualMeshClockInterval i := by
  rw [s.mutualMeshClock_elapsed]
  unfold mutualMeshClockInterval
  rcases i with ⟨c, i⟩
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have hRev : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = halfPieces k := by
      have h : i.rev.val + i.val + 1 = halfPieces k := by
        have hi := i.isLt
        have hLen := s.pieceCount
        have hr : i.rev.val = s.lengths.length + 1 - (i.val + 1) := rfl
        omega
      exact_mod_cast h
    rw [s.armDuration_val, ← hRev]
    constructor <;> nlinarith [mul_nonneg q.property.1 s.halfTime.property.le,
      mul_nonneg (sub_nonneg.mpr q.property.2) s.halfTime.property.le]
  · simp only [ite_true]
    constructor <;> nlinarith [mul_nonneg q.property.1 s.halfTime.property.le,
      mul_nonneg (sub_nonneg.mpr q.property.2) s.halfTime.property.le]

private theorem freezeSlotClock_eq_mutualMeshClock_of_owner (F : Finset s.Active) (side : Bool) (i : Fin b.particles)
    (j : RemainingArm F) (hj : (s.physicalFreezeHalfPieces F side).owner i () = some j) :
    ∃ p : s.MutualMeshClockTag, ∀ u : Time, s.freezeSlotClock (side, i) u = s.mutualMeshClock p u := by
  have h : freezePieceOwner s F (s.edgeIndex.symm (side, i)) = some j := hj
  cases he : s.edgeIndex.symm (side, i) with
  | inl p =>
    refine ⟨(p.1.2, p.2), fun u ↦ ?_⟩
    simp only [freezeSlotClock, he, Sum.elim_inl]
    unfold freezePieceClock mutualMeshClock
    split <;> rfl
  | inr p => simp only [he, freezePieceOwner] at h; cases h

private theorem wholeInterval_overlap_diag (t : ℝ) (n : ℤ) (p : Time × Time)
    (hp : p ∈ (wholeInterval.comparisonTimes wholeInterval t).overlap n) : p.1 = p.2 := by
  change p ∈ wholeInterval.overlap wholeInterval n at hp
  unfold OpenArmCutInterval.overlap at hp
  split at hp
  · apply Subtype.ext
    have h := congrArg (fun q : Time ↦ (q : ℝ)) (mem_ofPred_eq.mp hp)
    change 0 + (1 - 0) * (p.1 : ℝ) = 0 + (1 - 0) * (p.2 : ℝ) at h
    simpa using h
  · exact hp.elim

/-- Every actual aggregate contact pair is two elementary physical clocks
at one common local phase, with an index set independent of the box size. -/
theorem freezeMutualTimes_overlap_exists_clocks (F : Finset s.Active) (e : s.MutualEdge F)
    (n : ℤ) (p : Time × Time) (hp : p ∈ (s.freezeMutualTimes F e).overlap n) :
    ∃ i j : s.MutualMeshClockTag, ∃ q : Time, p = (s.mutualMeshClock i q, s.mutualMeshClock j q) := by
  change p ∈ ⋃ c ∈ s.freezeMutualComparisons F e, (s.freezeOrientedComparison F e.out.1 c).imageOverlap n at hp
  obtain ⟨c, hc⟩ := mem_iUnion.mp hp
  obtain ⟨hC, h⟩ := mem_iUnion.mp hc
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨j, l, hj, hl, _, _⟩ := comparison_owners_of_mem s F e c hC
  obtain ⟨a, ha⟩ := s.freezeSlotClock_eq_mutualMeshClock_of_owner F c.1 c.2.1 j hj
  obtain ⟨d, hd⟩ := s.freezeSlotClock_eq_mutualMeshClock_of_owner F c.1 c.2.2.1.val l hl
  have hQQ := wholeInterval_overlap_diag s.halfTime.val n q hq
  let C := s.freezeOrientedComparison F e.out.1 c
  change ∃ i j : s.MutualMeshClockTag, ∃ w : Time, C.clockPair q = (s.mutualMeshClock i w, s.mutualMeshClock j w)
  unfold OpenArmOrientedComparison.clockPair
  have h₁ : C.firstClock q.1 = s.mutualMeshClock a q.1 := ha q.1
  have h₂ : C.secondClock q.2 = s.mutualMeshClock d q.1 := (hd q.2).trans (congrArg (s.mutualMeshClock d) hQQ.symm)
  split
  · exact ⟨d, a, q.1, Prod.ext h₂ h₁⟩
  · exact ⟨a, d, q.1, Prod.ext h₁ h₂⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

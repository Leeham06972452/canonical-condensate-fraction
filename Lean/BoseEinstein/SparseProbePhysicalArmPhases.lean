import BoseEinstein.SparseProbePhysicalSameArmContact
import BoseEinstein.ShortProbeCycleOccupationPieces

/-! Exact arm clocks and physical half-period phases for sparse replants. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking

open private wholePeriodCutVertex from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The time on a direct arm counted from its fixed outer anchor. -/
def sparseWholePeriodAnchorPieceTime (a : s.Arm) (i : Fin (s.lengths.length + 1)) (q : Time) : Time :=
  let v := openArmChainPieceTime s.halfTime s.lengths i q
  if a.2 then v else reverseTime v

/-- Cutting a sampled arm and reading the corresponding physical slot
keeps the exact continuous piece clock. -/
theorem sparseWholePeriod_reconstruct_armPiece (p : s.PriorSample)
    (a : s.Arm) (i : Fin (s.lengths.length + 1)) (q : Time) :
    (s.reconstruct p).2 (s.edgeIndex (.inl (a, i))) q =
      p.2.2 a (openArmChainPieceTime s.halfTime s.lengths i q) := by
  let R := (s.reconstruct p).2
  have h := s.pathRecords.apply_symm_apply
    ((fun a ↦ (s.cutArm (p.2.2 a)).2), p.2.1)
  have hRead := congrArg (fun z : s.PieceArray × s.ExteriorArray ↦ z.1 a i) h
  change (splitPi s.edgeIndex R).1 (a, i) = (s.cutArm (p.2.2 a)).2 i at hRead
  rw [splitPi_fst_apply] at hRead
  change R (s.edgeIndex (.inl (a, i))) q = _
  rw [hRead]
  have hFlat : (s.cutArm (p.2.2 a)).2 i = openArmChainPiece ⟨1, b.side⟩ s.lengths.length
      (openArmChainCut ⟨1, b.side⟩ s.halfTime s.lengths (p.2.2 a)) i :=
    openArmPieceCoordinates_flatten_apply _ _ _ _
  rw [hFlat]
  exact openArmChainPiece_apply_cut _ _ _ _ _ _

/-- The original orientation of an actual direct bridge is the
anchor-to-root reading of the reconstructed half-period slot. -/
theorem sparseWholePeriod_directArm_piece [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (y : Point) (β : Bridge.Noise)
    (i : Fin (s.lengths.length + 1)) (q : Time) :
    let a := sparseRootArmIndex s root d
    s.sparseWholePeriodDirectArm root z d y β (openArmChainPieceTime s.halfTime s.lengths i q) =
      openArmPinnedSamplePath b.side s.armDuration.val
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y, β)
        (s.sparseWholePeriodAnchorPieceTime a i q) := by
  intro a
  unfold sparseWholePeriodDirectArm chronologicalFreezeArm sparseWholePeriodAnchorPieceTime
  cases h : a.2 <;> simp only [a, h, Bool.false_eq_true, ite_false, ite_true, reverseConfigurationPath_apply]

theorem sparseWholePeriodAnchorPieceTime_val (a : s.Arm)
    (i : Fin (s.lengths.length + 1)) (q : Time) :
    (s.sparseWholePeriodAnchorPieceTime a i q : ℝ) =
      if a.2 then ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ)
      else 1 - ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) := by
  let v := openArmChainPieceTime s.halfTime s.lengths i q
  have h := (openArmChainPieceTime_physical s.halfTime s.lengths i q).trans
    (openArmChainPieceElapsed_replicate s.halfTime (halfPieces k - 1) i q)
  change s.armDuration.val * (v : ℝ) = _ at h
  rw [s.armDuration_val] at h
  have hCount : 0 < (halfPieces k : ℝ) := by
    unfold halfPieces
    positivity
  have hV : (v : ℝ) = ((i.val : ℝ) + (q : ℝ)) / (halfPieces k : ℝ) := by
    apply (eq_div_iff hCount.ne').mpr
    exact mul_right_cancel₀ s.halfTime.property.ne' (by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  cases ha : a.2
  · simp only [sparseWholePeriodAnchorPieceTime, ha, Bool.false_eq_true, ite_false]
    change 1 - (v : ℝ) = _
    rw [hV]
  · simpa only [sparseWholePeriodAnchorPieceTime, ha, ite_true] using hV

private theorem sparseWholePeriod_armSlot_phase (a : s.Arm) (i : Fin (s.lengths.length + 1)) :
    (s.edgeIndex (.inl (a, i))).1 =
      decide ((if a.2 then i.val else halfPieces k + i.val) % 2 ≠ 0) := by
  rw [s.edgeIndex_arm]
  rfl

/-- Two same-phase pieces of one arm have even index gap. -/
theorem sparseWholePeriod_sameArm_phase_parity (a : s.Arm)
    (i j : Fin (s.lengths.length + 1))
    (h : (s.edgeIndex (.inl (a, i))).1 = (s.edgeIndex (.inl (a, j))).1) :
    i.val % 2 = j.val % 2 := by
  rw [s.sparseWholePeriod_armSlot_phase, s.sparseWholePeriod_armSlot_phase] at h
  have h' := Bool.eq_iff_iff.mp h
  simp only [decide_eq_true_eq] at h'
  cases ha : a.2
  · simp only [ha, Bool.false_eq_true, ite_false] at h'
    omega
  · simp only [ha, ite_true] at h'
    omega

/-- For the odd half-period warm cut, boundary pieces of opposing arms
belong to opposite physical phases. Thus any equal-phase cross-arm pair
has at least one interior piece. -/
theorem sparseWholePeriod_crossArm_interior (a c : s.Arm) (hac : a.2 ≠ c.2)
    (i j : Fin (s.lengths.length + 1))
    (h : (s.edgeIndex (.inl (a, i))).1 = (s.edgeIndex (.inl (c, j))).1) :
    (0 < i.val ∧ i.val + 1 < halfPieces k) ∨
      (0 < j.val ∧ j.val + 1 < halfPieces k) := by
  rw [s.sparseWholePeriod_armSlot_phase, s.sparseWholePeriod_armSlot_phase] at h
  have h' := Bool.eq_iff_iff.mp h
  simp only [decide_eq_true_eq] at h'
  have hi := i.isLt.trans_le (le_of_eq s.pieceCount)
  have hj := j.isLt.trans_le (le_of_eq s.pieceCount)
  unfold halfPieces at hi hj h' ⊢
  cases ha : a.2 <;> cases hc : c.2
  · exact (hac (ha.trans hc.symm)).elim
  · simp only [ha, hc, Bool.false_eq_true, ite_false, ite_true] at h'
    omega
  · simp only [ha, hc, Bool.false_eq_true, ite_false, ite_true] at h'
    omega
  · exact (hac (ha.trans hc.symm)).elim

end
end BoseEinstein.OpenArmWholePeriodStitch

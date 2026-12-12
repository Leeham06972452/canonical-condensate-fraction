import BoseEinstein.OpenArmWholePeriodOpenPinsClearance

/-! Simultaneous whole-period pin buffers and the actual physical clearance. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private wholeInterval comparison_owners_of_mem from BoseEinstein.OpenArmWholePeriodPairDeficits
open private wholeInterval_overlap_diag from BoseEinstein.OpenArmWholePeriodMutualMeshClocks
open private freezePieceOwner from BoseEinstein.OpenArmWholePeriodFreezeSlices

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "H" => s.halfTime.val
local notation "T" => s.armDuration.val
local notation "I" => Fin (s.lengths.length + 1)

private theorem chrono_near_start (i : I) (q : Time) {buffer : ℝ} (hb : buffer < H)
    (hNear : ((i.val : ℝ) + (q : ℝ)) * H ≤ buffer) : i.val = 0 ∧ H * (q : ℝ) ≤ buffer := by
  have hInt : (i.val : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right s.halfTime.property).mp (by
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right q.property.1) s.halfTime.property.le).trans_lt (hNear.trans_lt hb))
  have hi : i.val = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hInt)
  exact ⟨hi, by simpa only [hi, Nat.cast_zero, zero_add, mul_comm] using hNear⟩

private theorem chrono_near_end (i : I) (q : Time) {buffer : ℝ} (hb : buffer < H)
    (hNear : T - ((i.val : ℝ) + (q : ℝ)) * H ≤ buffer) : i.val + 1 = halfPieces k ∧ H * (1 - (q : ℝ)) ≤ buffer := by
  rw [s.armDuration_val] at hNear
  have hh : ((halfPieces k : ℝ) - 1) * H < ((i.val : ℝ) + 1) * H := by
    nlinarith only [hNear, hb, mul_nonneg (sub_nonneg.mpr q.property.2) s.halfTime.property.le]
  have hi : (halfPieces k : ℝ) < (i.val : ℝ) + 2 := by
    have h := (mul_lt_mul_iff_of_pos_right s.halfTime.property).mp hh
    linarith only [h]
  have hi' : halfPieces k < i.val + 2 := by exact_mod_cast hi
  have hBound : i.val < halfPieces k := i.isLt.trans_le (le_of_eq s.pieceCount)
  have hI : i.val + 1 = halfPieces k := by omega
  have hI' : (i.val : ℝ) + 1 = halfPieces k := by exact_mod_cast hI
  rw [← hI'] at hNear
  exact ⟨hI, by nlinarith only [hNear]⟩

private theorem piecePhase_of_first_or_last (arm : s.Arm) (i : I) (hIndex : i.val = 0 ∨ i.val + 1 = halfPieces k) :
    (s.edgeIndex (.inl (arm,i))).1 = !arm.2 := by
  rw [s.edgeIndex_arm, wholePeriodChronologicalArmSlot]
  change decide ((if arm.2 then i.val else halfPieces k + i.val) % 2 ≠ 0) = !arm.2
  have hEven : i.val % 2 = 0 := by
    rcases hIndex with hZero | hEnd
    · rw [hZero]
    · have hi : i.val + 1 = 2 * k + 1 := hEnd
      omega
  rcases arm with ⟨j, d⟩
  cases d
  · change decide ((halfPieces k + i.val) % 2 ≠ 0) = true
    apply decide_eq_true
    unfold halfPieces
    omega
  · change decide (i.val % 2 ≠ 0) = false
    exact decide_eq_false (not_not_intro hEven)

private theorem piecePhase_of_comparable_pin_buffer (arm : s.Arm) (i : I) (q : Time) (pin : Bool) {buffer : ℝ}
    (hb : buffer < H) (hNear : T * |(s.freezePieceClock (arm,i) q : ℝ) - (subperiodBufferPin pin : ℝ)| ≤ buffer) :
    (s.edgeIndex (.inl (arm,i))).1 = !arm.2 ∧
    H * |(q : ℝ) - (subperiodBufferPin (if arm.2 then pin else !pin) : ℝ)| ≤ buffer := by
  let c := s.mutualMeshClock (arm.2,i) q
  have hClock : s.freezePieceClock (arm,i) q = c := by
    dsimp only [c, freezePieceClock, mutualMeshClock]
    split <;> rfl
  rw [hClock] at hNear
  have hElapsed : T * (c : ℝ) = if arm.2 then ((i.val : ℝ) + (q : ℝ)) * H
      else T - ((i.val : ℝ) + (q : ℝ)) * H := s.mutualMeshClock_elapsed (arm.2,i) q
  have hZero : ((0 : Time) : ℝ) = 0 := rfl
  have hOne : ((1 : Time) : ℝ) = 1 := rfl
  cases hArm : arm.2 <;> cases pin <;>
    simp only [hArm, hZero, hOne, subperiodBufferPin, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false] at hNear hElapsed ⊢
  · rw [sub_zero, abs_of_nonneg c.property.1, hElapsed] at hNear
    obtain ⟨hi, hq⟩ := s.chrono_near_end i q hb hNear
    refine ⟨by simpa only [hArm, Bool.not_false] using s.piecePhase_of_first_or_last arm i (Or.inr hi), ?_⟩
    rwa [abs_of_nonpos (sub_nonpos.mpr q.property.2), neg_sub]
  · rw [abs_of_nonpos (sub_nonpos.mpr c.property.2), neg_sub, mul_sub, mul_one, hElapsed] at hNear
    have hn : ((i.val : ℝ) + (q : ℝ)) * H ≤ buffer := by linarith only [hNear]
    obtain ⟨hi, hq⟩ := s.chrono_near_start i q hb hn
    refine ⟨by simpa only [hArm, Bool.not_false] using s.piecePhase_of_first_or_last arm i (Or.inl hi), ?_⟩
    rwa [sub_zero, abs_of_nonneg q.property.1]
  · rw [sub_zero, abs_of_nonneg c.property.1, hElapsed] at hNear
    obtain ⟨hi, hq⟩ := s.chrono_near_start i q hb hNear
    refine ⟨by simpa only [hArm, Bool.not_true] using s.piecePhase_of_first_or_last arm i (Or.inl hi), ?_⟩
    rwa [sub_zero, abs_of_nonneg q.property.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr c.property.2), neg_sub, mul_sub, mul_one, hElapsed] at hNear
    obtain ⟨hi, hq⟩ := s.chrono_near_end i q hb hNear
    refine ⟨by simpa only [hArm, Bool.not_true] using s.piecePhase_of_first_or_last arm i (Or.inr hi), ?_⟩
    rwa [abs_of_nonpos (sub_nonpos.mpr q.property.2), neg_sub]

private theorem freezeSlotClock_owner_pin_buffer (F : Finset s.Active) (phase : Bool) (j : Fin b.particles) (a : RemainingArm F)
    (ha : (s.physicalFreezeHalfPieces F phase).owner j () = some a) (q : Time) (pin : Bool) {buffer : ℝ}
    (hBuffer : buffer < H) (hNear : T * |(s.freezeSlotClock (phase,j) q : ℝ) - (subperiodBufferPin pin : ℝ)| ≤ buffer) :
    phase = !(s.freezeArmIndex a.val).2 ∧
    H * |(q : ℝ) - (subperiodBufferPin (if (s.freezeArmIndex a.val).2 then pin else !pin) : ℝ)| ≤ buffer := by
  have hOwner : freezePieceOwner s F (s.edgeIndex.symm (phase, j)) = some a := ha
  cases hSlot : s.edgeIndex.symm (phase, j) with
  | inr piece => simp only [hSlot, freezePieceOwner] at hOwner; cases hOwner
  | inl piece =>
    have hArm : piece.1 = s.freezeArmIndex a.val := by
      simp only [hSlot, freezePieceOwner] at hOwner
      split at hOwner
      · cases hOwner
      · have hd := congrArg Subtype.val (Option.some.inj hOwner)
        exact ((s.freezeArmIndex).apply_symm_apply piece.1).symm.trans (congrArg s.freezeArmIndex hd)
    have hEdge : s.edgeIndex (.inl (piece.1, piece.2)) = (phase,j) := by
      rw [← hSlot, Equiv.apply_symm_apply]
    unfold freezeSlotClock at hNear
    rw [hSlot] at hNear
    have h := s.piecePhase_of_comparable_pin_buffer piece.1 piece.2 q pin hBuffer hNear
    rw [hEdge, hArm] at h
    exact h

private theorem comparable_piece_pin_types (F : Finset s.Active) (phase : Bool) (j l : Fin b.particles)
    (a c : RemainingArm F) (ha : (s.physicalFreezeHalfPieces F phase).owner j () = some a)
    (hc : (s.physicalFreezeHalfPieces F phase).owner l () = some c) (hne : a ≠ c)
    (q : Time) (p₁ p₂ : Bool) {buffer : ℝ} (hBuffer : 2 * buffer < H)
    (h₁ : T * |(s.freezeSlotClock (phase,j) q : ℝ) - (subperiodBufferPin p₁ : ℝ)| ≤ buffer)
    (h₂ : T * |(s.freezeSlotClock (phase,l) q : ℝ) - (subperiodBufferPin p₂ : ℝ)| ≤ buffer) :
    p₁ = p₂ ∧ a.val.1 ≠ c.val.1 := by
  have hb : buffer < H := by linarith only [hBuffer, s.halfTime.property]
  obtain ⟨hF₁, hQ₁⟩ := s.freezeSlotClock_owner_pin_buffer F phase j a ha q p₁ hb h₁
  obtain ⟨hF₂, hQ₂⟩ := s.freezeSlotClock_owner_pin_buffer F phase l c hc q p₂ hb h₂
  have hDir : (s.freezeArmIndex a.val).2 = (s.freezeArmIndex c.val).2 := Bool.not_injective (hF₁.symm.trans hF₂)
  have hSame : p₁ = p₂ := by
    rw [← hDir] at hQ₂
    cases hd : (s.freezeArmIndex a.val).2 <;> cases p₁ <;> cases p₂
    all_goals first | rfl | (
      have hZero : ((0 : Time) : ℝ) = 0 := rfl
      have hOne : ((1 : Time) : ℝ) = 1 := rfl
      simp only [hd, subperiodBufferPin, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        ite_true, ite_false, hZero, hOne, sub_zero, abs_of_nonneg q.property.1,
        abs_of_nonpos (sub_nonpos.mpr q.property.2), neg_sub] at hQ₁ hQ₂
      exfalso
      nlinarith only [hQ₁, hQ₂, hBuffer])
  refine ⟨hSame, fun he ↦ hne (Subtype.ext (s.freezeArmIndex.injective (Prod.ext ?_ hDir)))⟩
  exact he

set_option maxHeartbeats 1250000 in
/-- Simultaneous full-arm pin buffers in an actual comparison always
have the same pin kind and belong to distinct marked names. -/
theorem freezeMutualTimes_nearPins_same_kind (F : Finset s.Active) (e : s.MutualEdge F) (n : ℤ) (p : Time × Time)
    (hp : p ∈ (s.freezeMutualTimes F e).overlap n) (a c : Bool) {buffer : ℝ} (hBuffer : 2 * buffer < H)
    (ha : T * |(p.1 : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer)
    (hc : T * |(p.2 : ℝ) - (subperiodBufferPin c : ℝ)| ≤ buffer) :
    a = c ∧ e.out.1.val.1 ≠ e.out.2.val.1 := by
  change p ∈ ⋃ q ∈ s.freezeMutualComparisons F e, (s.freezeOrientedComparison F e.out.1 q).imageOverlap n at hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hp
  obtain ⟨hqMem, hs⟩ := mem_iUnion.mp hq
  obtain ⟨w, hw, rfl⟩ := hs
  obtain ⟨i, j, hi, hj, hNe, hPair⟩ := comparison_owners_of_mem s F e q hqMem
  have hwEq := wholeInterval_overlap_diag s.halfTime.val n w hw
  have hOut : s(e.out.1,e.out.2) = e := Quot.out_eq e
  let C := s.freezeOrientedComparison F e.out.1 q
  rcases Sym2.eq_iff.mp (hPair.trans hOut.symm) with ⟨hiEq,hjEq⟩ | ⟨hiEq,hjEq⟩
  · have hSwap : C.swapped = false := by
      change decide ((s.physicalFreezeHalfPieces F q.1).owner q.2.1 () ≠ some e.out.1) = false
      simp [hi, hiEq]
    rw [OpenArmOrientedComparison.clockPair, hSwap] at ha hc
    change T * |(s.freezeSlotClock (q.1,q.2.1) w.1 : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer at ha
    change T * |(s.freezeSlotClock (q.1,q.2.2.1.val) w.2 : ℝ) - (subperiodBufferPin c : ℝ)| ≤ buffer at hc
    rw [← hwEq] at hc
    simpa only [hiEq, hjEq] using s.comparable_piece_pin_types F q.1 q.2.1 q.2.2.1.val i j hi hj hNe w.1 a c hBuffer ha hc
  · have hSwap : C.swapped = true := by
      change decide ((s.physicalFreezeHalfPieces F q.1).owner q.2.1 () ≠ some e.out.1) = true
      rw [hi, ← hjEq]
      exact decide_eq_true (fun h ↦ hNe (Option.some.inj h))
    rw [OpenArmOrientedComparison.clockPair, hSwap] at ha hc
    change T * |(s.freezeSlotClock (q.1,q.2.2.1.val) w.2 : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer at ha
    change T * |(s.freezeSlotClock (q.1,q.2.1) w.1 : ℝ) - (subperiodBufferPin c : ℝ)| ≤ buffer at hc
    rw [← hwEq] at ha
    have h := s.comparable_piece_pin_types F q.1 q.2.1 q.2.2.1.val i j hi hj hNe w.1 c a hBuffer hc ha
    exact ⟨h.1.symm, by simpa only [hiEq, hjEq] using h.2.symm⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

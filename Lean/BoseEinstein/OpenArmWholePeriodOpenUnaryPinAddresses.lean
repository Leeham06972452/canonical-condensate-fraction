import BoseEinstein.OpenArmWholePeriodOpenUnaryHalfMass
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeReadout

/-! Physical endpoint identifiers of the clipped bath and moving pieces. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private armStart armEnd armVertex armOffset armJointAddress exteriorStart exteriorEnd
  from BoseEinstein.OpenArmWholePeriodStitchFibres
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private freezeSlotClock_owner_pin_buffer chrono_near_start chrono_near_end from BoseEinstein.OpenArmWholePeriodComparablePins

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "T" => s.armDuration.val
local notation "h₀" => s.halfTime.val

/-- The left or right original vertex of an elementary physical piece. -/
def physicalFreezePiecePin (p : s.PhysicalFreezePiece) (endPin : Bool) : s.PhysicalFreezeVertex :=
  match p with
  | .inr e => .inr (if endPin then exteriorEnd s e else exteriorStart s e)
  | .inl (a,i) =>
    if endPin then
      if h : i.val < s.lengths.length then .inl (a, ⟨i.val,h⟩) else .inr (armEnd s a)
    else
      if h : i.val = 0 then .inr (armStart s a)
      else .inl (a, ⟨i.val - 1, by omega⟩)

theorem physicalFreezePiecePin_index (p : s.PhysicalFreezePiece) (endPin : Bool) :
    s.physicalFreezeVertexIndex (s.physicalFreezePiecePin p endPin) =
      if endPin then (originalWholePeriodEdge s.closure (s.edgeIndex p)).2 else s.edgeIndex p := by
  rcases p with ⟨a,i⟩ | e
  · have hSlot : s.edgeIndex (.inl (a,i)) = armVertex s a i.val := by
      rw [s.edgeIndex_arm]
      rcases a with ⟨x,c⟩
      cases c <;> simp [wholePeriodChronologicalArmSlot, armVertex, armOffset]
    rw [hSlot]
    have hRight : (originalWholePeriodEdge s.closure (armVertex s a i.val)).2 = armVertex s a (i.val + 1) := by
      unfold armVertex
      rw [originalWholePeriodEdge_wholePeriodPieceSlot, Nat.add_assoc]
    cases endPin
    · simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false]
      by_cases hi : i.val = 0
      · rw [dite_eq_left hi]
        exact congrArg (armVertex s a) hi.symm
      · rw [dite_eq_right hi]
        change wholePeriodArmJointAddress s.closure k s.Active (s.jointIndex (a,⟨i.val - 1,by omega⟩)) =
          armVertex s a i.val
        rw [armJointAddress s, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    · simp only [physicalFreezePiecePin, ite_true, hRight]
      by_cases hi : i.val < s.lengths.length
      · rw [dite_eq_left hi]
        exact armJointAddress s a ⟨i.val,hi⟩
      · rw [dite_eq_right hi]
        change armVertex s a (halfPieces k) = armVertex s a (i.val + 1)
        exact congrArg (armVertex s a) (by have := s.pieceCount; have := i.isLt; omega)
  · cases endPin <;> rfl

theorem physicalFreezePiecePin_mem_frozenVertices (t : s.FreeRootTag) [Fintype s.Exterior]
    (r u clearance : ℝ) (cap visitors : ℕ) (d : s.PhysicalFreezeRecords) (p : s.PhysicalFreezePiece)
    (hp : p ∈ openArmFrozenPieceIds (s.physicalFreezeLayout r u clearance cap visitors) t.frozen d)
    (endPin : Bool) :
    s.physicalFreezePiecePin p endPin ∈
      openArmFrozenVertexIds (s.physicalFreezeLayout r u clearance cap visitors) t.frozen d := by
  rcases p with ⟨a,i⟩ | e
  · simp only [openArmFrozenPieceIds, physicalFreezeLayout, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, physicalFreezeExteriorPieces, physicalFreezeArmPieces,
      Finset.mem_image, Sum.inr_ne_inl, exists_false, false_or, Sum.inl.injEq] at hp
    obtain ⟨j,hj,side,e,he⟩ := hp
    cases he
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_biUnion.mpr
    refine ⟨j,hj,Finset.mem_biUnion.mpr ⟨side,Finset.mem_univ _,?_⟩⟩
    change s.physicalFreezePiecePin (.inl (s.freezeArmIndex (j,side),i)) endPin ∈
      s.physicalFreezeArmVertices j side
    cases endPin
    · by_cases hi : i.val = 0
      · simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, hi, dite_true]
        cases hd : (s.freezeArmIndex (j,side)).2
        · rw [show Sum.inr (armStart s (s.freezeArmIndex (j,side))) = s.physicalFreezeMark j side by
            simp [physicalFreezeMark, hd]]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [show Sum.inr (armStart s (s.freezeArmIndex (j,side))) =
              s.physicalFreezeAnchor (s.freezeArmIndex (j,side)) by simp [physicalFreezeAnchor, hd]]
          exact Finset.mem_insert_self _ _
      · simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, hi, dite_false,
          physicalFreezeArmVertices]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩))
    · by_cases hi : i.val < s.lengths.length
      · simp only [physicalFreezePiecePin, ite_true, hi, dite_true, physicalFreezeArmVertices]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩))
      · simp only [physicalFreezePiecePin, ite_true, hi, dite_false]
        cases hd : (s.freezeArmIndex (j,side)).2
        · rw [show Sum.inr (armEnd s (s.freezeArmIndex (j,side))) =
              s.physicalFreezeAnchor (s.freezeArmIndex (j,side)) by simp [physicalFreezeAnchor, hd]]
          exact Finset.mem_insert_self _ _
        · rw [show Sum.inr (armEnd s (s.freezeArmIndex (j,side))) = s.physicalFreezeMark j side by
            simp [physicalFreezeMark, hd]]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · refine Finset.mem_union.mpr (Or.inl ?_)
    change s.physicalFreezePiecePin (.inr e) endPin ∈ s.physicalFreezeExteriorVertices
    cases endPin
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))

theorem freezeSlotClock_pin_address (F : Finset s.Active) (c : Bool) (i : Fin b.particles)
    (j : RemainingArm F) (hi : (s.physicalFreezeHalfPieces F c).owner i () = some j)
    (d : Bool) (q : Time) {buffer : ℝ} (hb : buffer < h₀)
    (hn : T * |(s.freezeSlotClock (c,i) q : ℝ) - (subperiodBufferPin d : ℝ)| ≤ buffer) :
    let a := s.freezeArmIndex j.val
    let e := if a.2 then d else !d
    (s.physicalFreezePiecePin (s.edgeIndex.symm (c,i)) e =
      if d then s.physicalFreezeMark j.val.1 j.val.2 else s.physicalFreezeAnchor a) ∧
    h₀ * |(q : ℝ) - (subperiodBufferPin e : ℝ)| ≤ buffer := by
  intro a e
  obtain ⟨f,hf⟩ := s.exists_freezeSlot_eq_of_owner F c i j hi
  have hClock : s.freezeSlotClock (c,i) q = s.mutualMeshClock (a.2,f) q := by
    simp only [freezeSlotClock, hf, Sum.elim_inl]
    unfold freezePieceClock mutualMeshClock
    split <;> rfl
  have hElapsed := s.mutualMeshClock_elapsed (a.2,f) q
  obtain ⟨_,hLocal⟩ := freezeSlotClock_owner_pin_buffer s F c i j hi q d hb hn
  refine ⟨?_,hLocal⟩
  rw [hf]
  rw [hClock] at hn
  let p := s.mutualMeshClock (a.2,f) q
  change T * (p : ℝ) = if a.2 then ((f.val : ℝ) + (q : ℝ)) * h₀
    else T - ((f.val : ℝ) + (q : ℝ)) * h₀ at hElapsed
  change T * |(p : ℝ) - (subperiodBufferPin d : ℝ)| ≤ buffer at hn
  change s.physicalFreezePiecePin (.inl (a,f)) (if a.2 then d else !d) =
    if d then _ else _
  cases hDir : a.2 <;> cases d <;>
    simp only [hDir, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false] at hElapsed ⊢
  · change T * |(p : ℝ) - 0| ≤ buffer at hn
    rw [sub_zero, abs_of_nonneg p.property.1, hElapsed] at hn
    obtain ⟨hfLast,_⟩ := chrono_near_end s f q hb hn
    have hfNot : ¬ f.val < s.lengths.length := by have := s.pieceCount; omega
    simp only [physicalFreezePiecePin, ite_true, hfNot, dite_false, physicalFreezeAnchor, hDir,
      Bool.false_eq_true, ite_false]
  · change T * |(p : ℝ) - 1| ≤ buffer at hn
    rw [abs_of_nonpos (sub_nonpos.mpr p.property.2), neg_sub, mul_sub, mul_one, hElapsed] at hn
    obtain ⟨hfFirst,_⟩ := chrono_near_start s f q hb (by linarith only [hn])
    change s.physicalFreezePiecePin (.inl (a,f)) false = .inr (if a.2 then armEnd s a else armStart s a)
    simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, hfFirst, dite_true, hDir]
  · change T * |(p : ℝ) - 0| ≤ buffer at hn
    rw [sub_zero, abs_of_nonneg p.property.1, hElapsed] at hn
    obtain ⟨hfFirst,_⟩ := chrono_near_start s f q hb hn
    simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, hfFirst, dite_true, physicalFreezeAnchor,
      hDir, ite_true]
  · change T * |(p : ℝ) - 1| ≤ buffer at hn
    rw [abs_of_nonpos (sub_nonpos.mpr p.property.2), neg_sub, mul_sub, mul_one, hElapsed] at hn
    obtain ⟨hfLast,_⟩ := chrono_near_end s f q hb hn
    have hfNot : ¬ f.val < s.lengths.length := by have := s.pieceCount; omega
    change s.physicalFreezePiecePin (.inl (a,f)) true = .inr (if a.2 then armEnd s a else armStart s a)
    simp only [physicalFreezePiecePin, ite_true, hfNot, dite_false, hDir]

end
end BoseEinstein.OpenArmWholePeriodStitch

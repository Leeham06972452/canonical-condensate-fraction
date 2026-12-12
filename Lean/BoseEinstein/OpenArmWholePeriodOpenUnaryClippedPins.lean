import BoseEinstein.OpenArmWholePeriodOpenUnaryRecordPins

/-! Actual clipped endpoint support and the resulting frozen-bath pin gap. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private physicalLift from BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry
open private freezeHalfPiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private freezePieceOwner from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private rootRemovedFrozenKernel from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "T" => s.armDuration.val
local notation "H" => s.halfTime.val

private theorem chronologicalTime_elapsed (i : Fin (s.lengths.length + 1)) (q : Time) :
    T * (openArmChainPieceTime s.halfTime s.lengths i q : ℝ) =
      ((i.val : ℝ) + (q : ℝ)) * H := by
  have h := openArmChainPieceTime_physical s.halfTime s.lengths i q
  change T * (openArmChainPieceTime s.halfTime s.lengths i q : ℝ) = _ at h
  exact h.trans (openArmChainPieceElapsed_replicate s.halfTime (halfPieces k - 1) i q)

private theorem chronologicalTime_first (i : Fin (s.lengths.length + 1)) (hi : i.val = 0) :
    openArmChainPieceTime s.halfTime s.lengths i 0 = 0 := by
  apply Subtype.ext
  apply mul_left_cancel₀ s.armDuration.property.ne'
  rw [s.chronologicalTime_elapsed, hi, Nat.cast_zero]
  change (0 + 0) * H = T * 0
  simp

private theorem chronologicalTime_last (i : Fin (s.lengths.length + 1)) (hi : i.val + 1 = halfPieces k) :
    openArmChainPieceTime s.halfTime s.lengths i 1 = 1 := by
  apply Subtype.ext
  apply mul_left_cancel₀ s.armDuration.property.ne'
  rw [s.chronologicalTime_elapsed]
  change ((i.val : ℝ) + 1) * H = T * 1
  rw [mul_one, s.armDuration_val]
  exact congrArg (fun x : ℝ ↦ x * H) (by exact_mod_cast hi)

private theorem chronologicalTime_adjacent (i : Fin (s.lengths.length + 1)) (hi : i.val ≠ 0) :
    openArmChainPieceTime s.halfTime s.lengths i 0 =
      openArmChainPieceTime s.halfTime s.lengths (⟨i.val - 1, by omega⟩ : Fin s.lengths.length).castSucc 1 := by
  apply Subtype.ext
  apply mul_left_cancel₀ s.armDuration.property.ne'
  rw [s.chronologicalTime_elapsed, s.chronologicalTime_elapsed]
  change ((i.val : ℝ) + 0) * H = (((i.val - 1 : ℕ) : ℝ) + 1) * H
  rw [add_zero, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one, sub_add_cancel]

/-- Both cut endpoints of an actual clipped arm read the corresponding
chronological joint or the full arm's prescribed exposed pin. -/
theorem physicalFreezePath_arm_pin (D : s.LiftedExterior × s.PhysicalFreezeRecords)
    (a : s.Arm) (i : Fin (s.lengths.length + 1)) (d : Bool)
    (hFit : let γ := s.chronologicalFreezeArm a ((D.2 (s.freezeArmIndex.symm a).1 (s.freezeArmIndex.symm a).2).1)
      (γ 0, γ 1) = s.armEndpoints D.1.1 a) :
    localTorusPositionProject b.side (s.physicalFreezePath D (.inl (a,i)) (subperiodBufferPin d)) =
      s.physicalFreezeVertex D (s.physicalFreezePiecePin (.inl (a,i)) d) := by
  let p := (D.2 (s.freezeArmIndex.symm a).1 (s.freezeArmIndex.symm a).2).1
  let γ := s.chronologicalFreezeArm a p
  have hProj (q : Time) : localTorusPositionProject b.side (s.physicalFreezePath D (.inl (a,i)) q) =
      γ (openArmChainPieceTime s.halfTime s.lengths i q) 0 := by
    calc
      _ = freezeHalfPiece s (a,i) p q 0 := by
        rw [s.freezeHalfPiece_eq_clock, ContinuousMap.comp_apply, openArmPinnedSamplePath_apply]
        rfl
      _ = _ := by
        change (openArmNumberedChain ⟨1,b.side⟩ s.lengths.length
          (openArmChainCut ⟨1,b.side⟩ s.halfTime s.lengths γ)).2 i q 0 = _
        rw [openArmNumberedChain_piece, openArmChainPiece_apply_cut]
  rw [hProj]
  cases d
  · change γ (openArmChainPieceTime s.halfTime s.lengths i 0) 0 = _
    by_cases hi : i.val = 0
    · rw [s.chronologicalTime_first i hi]
      change γ 0 0 = s.physicalFreezeVertex D
        (if h : i.val = 0 then .inr (armStart s a) else .inl (a,⟨i.val - 1,by omega⟩))
      rw [dite_eq_left hi]
      exact congrFun (congrArg Prod.fst hFit) 0
    · rw [s.chronologicalTime_adjacent i hi]
      simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, hi, dite_false]
      let i' : Fin s.lengths.length := ⟨i.val - 1, by omega⟩
      exact (congrFun (openArmNumberedChain_joint_cut ⟨1,b.side⟩ s.halfTime s.lengths γ i') 0).symm
  · change γ (openArmChainPieceTime s.halfTime s.lengths i 1) 0 = _
    by_cases hi : i.val < s.lengths.length
    · simp only [physicalFreezePiecePin, ite_true, hi, dite_true]
      let i' : Fin s.lengths.length := ⟨i.val,hi⟩
      exact (congrFun (openArmNumberedChain_joint_cut ⟨1,b.side⟩ s.halfTime s.lengths γ i') 0).symm
    · have hLast : i.val + 1 = halfPieces k := by have := s.pieceCount; have := i.isLt; omega
      rw [s.chronologicalTime_last i hLast]
      simp only [physicalFreezePiecePin, ite_true, hi, dite_false]
      exact congrFun (congrArg Prod.snd hFit) 0

variable (t : s.FreeRootTag) [Fintype s.Exposed] [Fintype s.Exterior]
variable (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "recorded" => openRootRecordedSample s t x y fill

set_option synthInstance.maxHeartbeats 185000 in
set_option maxHeartbeats 1100000 in
/-- On the original root-removed prior all frozen clips end at the very
vertices used by the recorded-arm clearance test. -/
theorem rootRemovedFreezeRecordMeasure_frozenPiecePins_fit_ae :
    ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root,
      s.OpenRootFrozenPiecePinsFit t x y r u clearance cap visitors fill z := by
  have hMap : MeasurePreserving Prod.fst (s.rootRemovedFreezeRecordMeasure F t.root)
      (s.rootRemovedExteriorMeasure t.root) := by
    refine ⟨measurable_fst,?_⟩
    change ((s.rootRemovedExteriorMeasure t.root) ⊗ₘ rootRemovedFrozenKernel s F t.root).fst = _
    exact Measure.fst_compProd _ _
  have hExterior := hMap.quasiMeasurePreserving.ae (s.rootRemovedExteriorMeasure_pathPins_ae t x)
  filter_upwards [hExterior, s.rootRemovedFreezeRecordMeasure_frozen_pathPins_ae t x] with z hExterior hFrozen
  intro p hp d
  change localTorusPositionProject b.side (s.physicalFreezePath (recorded z) p (subperiodBufferPin d)) = _
  cases p with
  | inr p =>
    let p₀ := (recorded z).1.2 p
    change localTorusPositionProject b.side (physicalLift H p₀ (subperiodBufferPin d)) = _
    rw [physicalLift, ← openArmPinnedSamplePath_apply]
    have h := hExterior p
    cases d
    · exact congrFun (congrArg Prod.fst h) 0
    · exact congrFun (congrArg Prod.snd h) 0
  | inl p =>
    rcases p with ⟨a,i⟩
    apply s.physicalFreezePath_arm_pin
    have hOwner := (s.mem_openArmFrozenPieceIds_iff_freezePieceOwner_none t r u clearance cap visitors
      (recorded z).2 (.inl (a,i))).mp hp
    let l := s.freezeArmIndex.symm a
    have hl : l.1 ∈ F := by
      by_contra h
      simp only [freezePieceOwner, ← show l = s.freezeArmIndex.symm a from rfl, h, dite_false] at hOwner
      cases hOwner
    have h := hFrozen ⟨l,hl⟩
    dsimp only at h
    rw [s.freezeArmIndex.apply_symm_apply] at h
    simpa only [openRootRecordedSample, splitArmRecord, show (s.freezeArmIndex.symm a).1 ∈ F from hl,
      dite_true, Prod.eta] using h

end
end BoseEinstein.OpenArmWholePeriodStitch

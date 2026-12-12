import BoseEinstein.OpenArmWholePeriodOpenUnaryPinAddresses

/-! Original later-freeze clearance implies the simultaneous unary bath gap. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "H" => s.physicalFreezeSampledLayout r u clearance cap visitors
local notation "recorded" => openRootRecordedSample s t x y fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "pin" => s.openRootAcceptedPins t x y
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill

/-- The projected endpoints of the retained physical clips agree with
their recorded original vertex positions. -/
def OpenRootFrozenPiecePinsFit (z : Z) : Prop :=
  ∀ p ∈ openArmFrozenPieceIds (H).layout F (recorded z).2, ∀ d : Bool,
    localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z p (subperiodBufferPin d)) =
      s.physicalFreezeVertex (recorded z) (s.physicalFreezePiecePin p d)

omit [Fintype s.Exterior] in
private theorem comparablePhysicalPiecePin_separate (c : Bool) (i l : Fin b.particles) (hil : i ≠ l)
    (e : Bool) :
    let a := s.physicalFreezePiecePin (s.edgeIndex.symm (c,i)) e
    let f := s.physicalFreezePiecePin (s.edgeIndex.symm (c,l)) e
    a ≠ f ∧ s.physicalFreezeVertexPhase a = s.physicalFreezeVertexPhase f := by
  intro a f
  have hA := s.physicalFreezePiecePin_index (s.edgeIndex.symm (c,i)) e
  have hF := s.physicalFreezePiecePin_index (s.edgeIndex.symm (c,l)) e
  rw [Equiv.apply_symm_apply] at hA hF
  change s.physicalFreezeVertexIndex a = _ at hA
  change s.physicalFreezeVertexIndex f = _ at hF
  constructor
  · intro he
    have h := congrArg s.physicalFreezeVertexIndex he
    rw [hA,hF] at h
    cases e
    · exact hil (congrArg Prod.snd h)
    · apply hil
      exact congrArg Prod.snd ((wholePeriodHalfStep s.closure (Equiv.refl _) (Equiv.refl _)).injective h)
  · unfold physicalFreezeVertexPhase
    rw [hA,hF]
    cases e <;> cases c <;> rfl

set_option maxHeartbeats 1700000 in
/-- Both identified pins have the same phase and distinct original
vertex IDs, so the actual accepted-arm later test supplies the gap. -/
theorem openRootUnaryBathPinGap_of_fitted_frozen (z : Z) (j : R) (hNZ : tested j z univ ≠ 0)
    (hFit : s.OpenRootFrozenPiecePinsFit t x y r u clearance cap visitors fill z)
    {buffer : ℝ} (hBuffer : buffer < s.halfTime.val) :
    s.OpenRootUnaryBathPinGap t x y r u clearance cap visitors fill z j buffer clearance := by
  obtain ⟨a, ha, hTag, hAnchor⟩ :=
    s.exists_openRootAllowed_fitted t v x y r u clearance cap visitors fill z j hNZ
  let D := recorded z
  let C := (H).context D
  let p := (a, ends z.1 j.val.1 j.val.2)
  have hPass : ¬ C.laterArmBad (openArmFrozenPieceIds (H).layout F D.2)
      (openArmFrozenVertexIds (H).layout F D.2) j.val.1 j.val.2 p :=
    (ha (Finset.mem_univ _)).2
  intro c i l hil hi hl q d hNear
  let f := s.edgeIndex.symm (c,l)
  have hf : f ∈ openArmFrozenPieceIds (H).layout F D.2 := (Finset.mem_filter.mp hl).1
  let e := if (s.freezeArmIndex j.val).2 then d else !d
  let cut := s.physicalFreezePiecePin f e
  have hCut := s.physicalFreezePiecePin_mem_frozenVertices t r u clearance cap visitors D.2 f hf e
  have hFit' := hFit f hf e
  obtain ⟨hOwn,hElapsed⟩ := s.freezeSlotClock_pin_address F c i j hi d q hBuffer hNear
  have hIDs := s.comparablePhysicalPiecePin_separate c i l hil e
  dsimp only at hOwn hIDs
  rw [hOwn] at hIDs
  refine ⟨e,hElapsed,?_⟩
  rw [hFit']
  suffices hh : ¬ C.frozenVertexTooClose j.val.1 j.val.2 p cut by
    cases d
    · have hID : s.physicalFreezeAnchor a.1 ≠ cut := by
        rw [hTag]
        exact hIDs.1
      have hPhase : s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a.1) = s.physicalFreezeVertexPhase cut := by
        rw [hTag]
        exact hIDs.2
      by_contra hDistance
      apply hh
      apply Or.inl
      refine ⟨⟨hID,hPhase⟩,?_⟩
      change torusDistance b.side (openArmPhysicalAnchor b.side a) (s.physicalFreezeVertex D cut) ≤ clearance
      rw [hAnchor]
      exact (lt_of_not_ge hDistance).le
    · have hID : s.physicalFreezeMark j.val.1 j.val.2 ≠ cut := hIDs.1
      have hPhase : (0 : Fin 3) = s.physicalFreezeVertexPhase cut := by
        simpa only [physicalFreezeVertexPhase, s.physicalFreezeMark_index, ite_true] using hIDs.2
      by_contra hDistance
      apply hh
      apply Or.inr
      refine ⟨⟨hID,hPhase⟩,?_⟩
      change torusDistance b.side (ends z.1 j.val.1 j.val.2) (s.physicalFreezeVertex D cut) ≤ clearance
      rw [← s.openRootAcceptedPins_mark t x y z j]
      exact (lt_of_not_ge hDistance).le
  exact fun hClose ↦ hPass (Or.inr (Or.inr ⟨cut,hCut,hClose⟩))

end
end BoseEinstein.OpenArmWholePeriodStitch

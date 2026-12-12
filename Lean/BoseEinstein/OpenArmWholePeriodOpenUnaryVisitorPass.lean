import BoseEinstein.OpenArmWholePeriodOpenUnaryClippedPins

/-! Local visitor and pin geometry from actual arm admission before weighting. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private openRootRecordedSample physicalFreezePath_openRootRecordedSample
  physicalFreezeVertex_openRootRecordedSample root_not_mem_frozenVertices
  from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private openRootUnaryVisits_iff from BoseEinstein.OpenArmWholePeriodOpenUnaryPieces
open private comparablePhysicalPiecePin_separate from BoseEinstein.OpenArmWholePeriodOpenUnaryPinGap

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "h" => s.halfTime.val
local notation "H" => s.physicalFreezeSampledLayout r u clearance cap visitors
local notation "recorded" => openRootRecordedSample s t x y fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "pin" => s.openRootAcceptedPins t x y
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms
  (s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill) Finset.univ F ends fill

/-- A passing arm with the prescribed anchor supplies the cap and
regularity of the original clipped visitors before weighting. -/
theorem openRootUnaryVisitors_card_regular_of_allowed (z : Z) (j : R) (a : s.FreezeArm)
    (ha : a ∈ allowed z j) (hAnchor : openArmPhysicalAnchor b.side a = (pin z j).1 0) :
    (s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j).card ≤ visitors ∧
      ∀ p ∈ s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j,
        RegularPiece u
          (fun q ↦ (WithLp.toLp 2 (s.openRootUnaryFrozenPath t x y fill z p
            (openArmElapsedClock h q)) : Position)) (Icc 0 h) := by
  let D := recorded z
  let C := (H).context D
  let P := openArmFrozenPieceIds (H).layout F D.2
  let V := openArmFrozenVertexIds (H).layout F D.2
  let a' := (a, ends z.1 j.val.1 j.val.2)
  have hPass : ¬ C.laterArmBad P V j.val.1 j.val.2 a' := (ha (Finset.mem_univ _)).2
  have hEq : P.filter (C.visits a) = s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j := by
    ext p
    rw [Finset.mem_filter, openRootUnaryVisitors, Finset.mem_filter]
    exact and_congr_right (fun _ ↦ openRootUnaryVisits_iff s t x y r u clearance cap visitors fill z j a hAnchor p)
  constructor
  · by_contra hTooMany
    apply hPass
    have hCount := lt_of_not_ge hTooMany
    rw [← hEq] at hCount
    exact Or.inl hCount
  · intro p hp
    rw [← hEq, Finset.mem_filter] at hp
    by_contra hIrregular
    apply hPass
    exact Or.inr (Or.inl ⟨p, hp.1, hp.2, hIrregular⟩)


set_option maxHeartbeats 1700000 in
/-- Both identified pins have the same phase and distinct original
vertex IDs, so the actual accepted-arm later test supplies the gap. -/
theorem openRootUnaryBathPinGap_of_allowed_fitted_frozen (z : Z) (j : R) (a : s.FreezeArm)
    (ha : a ∈ allowed z j) (hTag : a.1 = s.freezeArmIndex j.val)
    (hAnchor : openArmPhysicalAnchor b.side a = (pin z j).1 0)
    (hFit : s.OpenRootFrozenPiecePinsFit t x y r u clearance cap visitors fill z)
    {buffer : ℝ} (hBuffer : buffer < s.halfTime.val) :
    s.OpenRootUnaryBathPinGap t x y r u clearance cap visitors fill z j buffer clearance := by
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
  have hIDs := comparablePhysicalPiecePin_separate s c i l hil e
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


/-- Moving the split root leaves every fitted frozen clip and its
assigned endpoint unchanged. -/
theorem openRootFrozenPiecePinsFit_congr (x' y' : Torus b.side) (z : Z)
    (hFit : s.OpenRootFrozenPiecePinsFit t x' y' r u clearance cap visitors fill z) :
    s.OpenRootFrozenPiecePinsFit t x y r u clearance cap visitors fill z := by
  intro p hp d
  let D := recorded z
  let D' := openRootRecordedSample s t x' y' fill z
  have hV := s.physicalFreezePiecePin_mem_frozenVertices t r u clearance cap visitors D.2 p hp d
  have hAvoid : s.physicalFreezePiecePin p d ≠ Sum.inr (s.rootExposedVertex t.root) := by
    intro he
    exact root_not_mem_frozenVertices s t r u clearance cap visitors F (fun _ h₀ ↦ h₀) D.2 (he ▸ hV)
  unfold openRootUnaryFrozenPath
  rw [physicalFreezePath_openRootRecordedSample s t x y x' y' fill z p,
    physicalFreezeVertex_openRootRecordedSample s t x y x' y' fill z _ hAvoid]
  exact hFit p hp d

end
end BoseEinstein.OpenArmWholePeriodStitch

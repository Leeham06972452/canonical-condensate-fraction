import BoseEinstein.WarmTransportEndpointFlatnessClearance
import BoseEinstein.OpenArmWholePeriodOpenUnaryPinGap

/-! The physical cap bounds for exclusions near a positive terminal root. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private freezeMark_eq_rootExposed rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private openRootPhysicalFreezeEnds_nonroot_read from BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance
open private openRootRecordedSample physicalFreezePath_openRootRecordedSample
  from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "L" => b.side
local notation "H" => s.warmTerminalFrozenLayout t r reg clearance cap visitors fill
local notation "D" => fun z ↦ openRootRecordedSample s t 0 0 fill z
local notation "lay" => s.physicalFreezeLayout r reg clearance cap visitors
local notation "pieces" => fun z ↦ openArmFrozenPieceIds lay F (Prod.snd (D z))
local notation "vertices" => fun z ↦ openArmFrozenVertexIds lay F (Prod.snd (D z))
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm F)

set_option maxHeartbeats 1100000 in
/-- Each vertex of the actual frozen collection is a physical endpoint of
one of its elementary pieces. The terminal visitor cap can count these. -/
theorem exists_frozenPiece_pin_eq_of_mem_frozenVertices (d : s.PhysicalFreezeRecords)
    {w : s.PhysicalFreezeVertex} (hw : w ∈ openArmFrozenVertexIds lay F d) :
    ∃ p ∈ openArmFrozenPieceIds lay F d, ∃ side : Bool, s.physicalFreezePiecePin p side = w := by
  have hExterior (p : s.Exterior) : Sum.inr p ∈ openArmFrozenPieceIds lay F d :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
  have hArm (i : s.Active) (hi : i ∈ F) (side : Fin 2) (n : Fin (s.lengths.length + 1)) :
      Sum.inl (s.freezeArmIndex (i, side), n) ∈ openArmFrozenPieceIds lay F d :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
      ⟨side, Finset.mem_univ _, Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩⟩⟩))
  rcases Finset.mem_union.mp hw with hExt | hArms
  · rcases Finset.mem_union.mp hExt with hStart | hEnd
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hStart
      exact ⟨.inr p, hExterior p, false, rfl⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hEnd
      exact ⟨.inr p, hExterior p, true, rfl⟩
  · obtain ⟨i, hi, hArms⟩ := Finset.mem_biUnion.mp hArms
    obtain ⟨side, _, hp⟩ := Finset.mem_biUnion.mp hArms
    let a := s.freezeArmIndex (i, side)
    let first : Fin (s.lengths.length + 1) := ⟨0, Nat.succ_pos _⟩
    let last : Fin (s.lengths.length + 1) := ⟨s.lengths.length, Nat.lt_succ_self _⟩
    have hFirst : s.physicalFreezePiecePin (.inl (a, first)) false = .inr (armStart s a) := by
      simp only [physicalFreezePiecePin, Bool.false_eq_true, ite_false, first, dite_true]
    have hLast : s.physicalFreezePiecePin (.inl (a, last)) true = .inr (armEnd s a) := by
      simp only [physicalFreezePiecePin, ite_true, last, lt_self_iff_false, dite_false]
    change w ∈ insert (s.physicalFreezeAnchor a) (insert (s.physicalFreezeMark i side) _) at hp
    rcases Finset.mem_insert.mp hp with hw | hp
    · rw [hw]
      cases ha : a.2
      · exact ⟨.inl (a,last), hArm i hi side last, true, by simpa only [physicalFreezeAnchor, ha,
          Bool.false_eq_true, ite_false] using hLast⟩
      · exact ⟨.inl (a,first), hArm i hi side first, false, by simpa only [physicalFreezeAnchor, ha,
          ite_true] using hFirst⟩
    · rcases Finset.mem_insert.mp hp with hw | hp
      · rw [hw]
        have hMark : s.physicalFreezeMark i side = .inr (if a.2 then armEnd s a else armStart s a) := rfl
        cases ha : a.2
        · exact ⟨.inl (a,first), hArm i hi side first, false, by simpa only [hMark, ha, Bool.false_eq_true,
            ite_false] using hFirst⟩
        · exact ⟨.inl (a,last), hArm i hi side last, true, by simpa only [hMark, ha, ite_true] using hLast⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        let n : Fin (s.lengths.length + 1) := ⟨j.val, j.isLt.trans (Nat.lt_succ_self _)⟩
        refine ⟨.inl (a,n), hArm i hi side n, true, ?_⟩
        simp only [physicalFreezePiecePin, ite_true, n, dite_eq_left j.isLt]
        rfl

variable (v : Interaction)

local notation "tested" => fun x ↦ s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors F fill
local notation "branch" => fun x q z ↦ s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z

/-- All tested survivors have positive mass on an active diagonal branch. -/
theorem openRootTestedArmMass_ne_zero_of_branch (z : Z) (x : Torus L) (q : ℝ)
    (hPos : (branch x q z).toReal ≠ 0) (j : RemainingArm F) :
    tested x j z univ ≠ 0 := by
  intro hZero
  apply hPos
  unfold openRootPositiveBranchWeight openRootPositiveFrozenBase
  have hProd : (∏ j' : RemainingArm F, tested x j' z univ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hZero
  change ((_ * (∏ j' : RemainingArm F, tested x j' z univ)) * _).toReal = 0
  rw [hProd, mul_zero, zero_mul, ENNReal.toReal_zero]

omit [Fintype s.Exterior] in
private theorem rootAcceptedAnchor_eq (z : Z) (x : Torus L) (d : Fin 2) :
    (s.openRootAcceptedPins t x x z (rootArm d)).1 0 = s.rootRecordAnchor t d z := by
  rw [s.openRootAcceptedPins_anchor]
  let a := s.freezeArmIndex (t.root, d)
  change (s.freezePins a ((s.splitRootExposed t.root).symm (x, z.1.1))).1 0 =
    (s.freezePins a ((s.splitRootExposed t.root).symm (0, z.1.1))).1 0
  rw [s.freezePins_insertRootExposed, s.freezePins_insertRootExposed]

set_option maxHeartbeats 1200000 in
/-- Nearby frozen vertices are endpoints of the actual visited clips, so
their number is at most twice the original visitor cap. -/
theorem card_warmTerminalNearbyFrozenVertices_le
    (z : Z) (ξ : Torus L) (d : Fin 2) (hPos : tested ξ (rootArm d) z univ ≠ 0)
    (hFit : s.OpenRootFrozenPiecePinsFit t 0 0 r reg clearance cap visitors fill z)
    {R : ℝ} (hr : 0 < r) (hR : R ≤ r) :
    ((vertices z).filter fun w ↦ torusDistance L (s.rootRecordAnchor t d z) ((H z).vertexPosition w) ≤ 7 * R).card ≤
      2 * visitors := by
  let V := s.openRootUnaryVisitors t ξ ξ r reg clearance cap visitors fill z (rootArm d)
  let ends (p : s.PhysicalFreezePiece) := (Finset.univ : Finset Bool).image (s.physicalFreezePiecePin p)
  have hV := (s.openRootUnaryVisitors_card_regular t v ξ ξ r reg clearance cap visitors fill z (rootArm d) hPos).1
  calc
    _ ≤ (V.biUnion ends).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hwF, hwDist⟩ := Finset.mem_filter.mp hw
      obtain ⟨p, hp, e, he⟩ :=
        s.exists_frozenPiece_pin_eq_of_mem_frozenVertices t r reg clearance cap visitors (D z).2 hwF
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨hp, subperiodBufferPin e, ?_⟩
      have hPath : s.openRootUnaryFrozenPath t ξ ξ fill z p = s.openRootUnaryFrozenPath t 0 0 fill z p :=
        physicalFreezePath_openRootRecordedSample s t ξ ξ 0 0 fill z p
      rw [hPath, hFit p hp e, he, rootAcceptedAnchor_eq s t z ξ d]
      change torusDistance L (s.rootRecordAnchor t d z) ((H z).vertexPosition w) < 12 * r
      linarith only [hwDist, hR, hr]
    _ ≤ ∑ p ∈ V, (ends p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ V, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by decide)
    _ = 2 * V.card := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * visitors := Nat.mul_le_mul_left _ hV

set_option maxHeartbeats 1400000 in
/-- Each nearby active mark that survived freezing has a distinct nearby
incoming anchor, so the original anchor cap counts all those marks. -/
theorem card_warmTerminalNearbySurvivingMarks_le
    (z : Z) (ξ : Torus L) (d : Fin 2) (q : ℝ) (hPos : (branch ξ q z).toReal ≠ 0)
    {R : ℝ} (hr : 0 < r) (hR : R ≤ r) :
    (((Finset.univ.erase t.root).filter fun i ↦
      torusDistance L (s.rootRecordAnchor t d z) (s.openRootDeletionCenter t z i) ≤ 7 * R).filter
      fun i ↦ i ∉ F).card ≤ cap := by
  let j := rootArm d
  let record := attachFreezeRecord s t.root ξ F z
  let E := record.1.1
  let f (i : s.Active) := s.freezeArmIndex (i, 0)
  have hPosJ := s.openRootTestedArmMass_ne_zero_of_branch t r reg clearance cap visitors fill v z ξ q hPos j
  obtain ⟨p, hp, _, hP⟩ := s.exists_openRootAllowed_fitted t v ξ ξ r reg clearance cap visitors fill z j hPosJ
  have hObserved : (s.openRootAcceptedPins t ξ ξ z j).1 0 = s.observedFreezeAnchor F E j :=
    s.openRootAcceptedPins_anchor t ξ ξ z j
  have hCap := (s.confinement_and_cap_of_openRootAllowed t.root ξ ξ r reg clearance cap visitors F fill z j
    p (hP.trans hObserved) hp).2
  refine (Finset.card_le_card_of_injOn f (t := s.freezeAnchorNeighbors F r E j) ?_ ?_).trans hCap
  · intro i hi
    obtain ⟨hi', hiF⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiRoot, _⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hi').1
    have hNear := (Finset.mem_filter.mp hi').2
    let j' : RemainingArm F := ⟨(i, 0), hiF⟩
    have hPosJ' := s.openRootTestedArmMass_ne_zero_of_branch t r reg clearance cap visitors fill v z ξ q hPos j'
    have hChord := s.openRootAcceptedPins_dist_le_of_tested_ne_zero t v ξ ξ r reg clearance cap visitors fill z j' hPosJ'
    have hMark : (s.openRootAcceptedPins t ξ ξ z j').2 0 = s.openRootDeletionCenter t z i := by
      rw [s.openRootAcceptedPins_mark]
      exact s.openRootPhysicalFreezeEnds_congr_nonroot t ξ ξ 0 0 z i hiRoot 0
    have hAnchors := torusDistance_triangle L (s.rootRecordAnchor t d z)
      (s.openRootDeletionCenter t z i) ((s.freezePins (f i) E).1 0)
    rw [s.openRootAcceptedPins_anchor, hMark, torusDistance_comm] at hChord
    have hAnchor : s.observedFreezeAnchor F E j = s.rootRecordAnchor t d z :=
      hObserved.symm.trans (rootAcceptedAnchor_eq s t z ξ d)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change torusDistance L (s.observedFreezeAnchor F E j) ((s.freezePins (f i) E).1 0) ≤ 50 * r
    rw [hAnchor]
    change torusDistance L (s.openRootDeletionCenter t z i) ((s.freezePins (f i) E).1 0) ≤ 6 * r at hChord
    linarith only [hNear, hChord, hAnchors, hr, hR]
  · intro i _ j _ he
    exact congrArg Prod.fst (s.freezeArmIndex.injective he)

local notation "frozenNear" => fun z d R ↦ Finset.filter (fun w ↦
  torusDistance L (s.rootRecordAnchor t d z) (OpenArmPhysicalFreezeLayout.vertexPosition (H z) w) ≤ 7 * R)
    (vertices z)
local notation "activeNear" => fun z d R ↦ Finset.filter (fun i ↦
  torusDistance L (s.rootRecordAnchor t d z) (s.openRootDeletionCenter t z i) ≤ 7 * R)
    (Finset.univ.erase t.root)
local notation "frozenMark" => fun i : s.Active ↦ OpenArmWholePeriodStitch.physicalFreezeMark s i 0

omit [Fintype s.Exterior] in
private theorem frozenMark_eq (i : s.Active) :
    frozenMark i = .inr (s.rootExposedVertex i) :=
  congrArg Sum.inr (freezeMark_eq_rootExposed s (s.freezeArmIndex (i, 0)))

private theorem warmTerminalFrozenMark_position (z : Z) (i : s.Active) (hi : i ≠ t.root) :
    (H z).vertexPosition (frozenMark i) = s.openRootDeletionCenter t z i := by
  rw [frozenMark_eq]
  change ((s.splitRootExposed t.root).symm (0, z.1.1)) (s.rootExposedVertex i) =
    s.openRootPhysicalFreezeEnds t.root 0 0 z.1 i 0
  rw [openRootPhysicalFreezeEnds_nonroot_read s t 0 0 z i hi 0]
  exact s.insertRootExposed_other t.root 0 z.1.1
    ⟨s.rootExposedVertex i, fun h ↦ hi (rootExposedVertex_injective s h)⟩

set_option maxHeartbeats 1000000 in
/-- The duplicate active-name entries of frozen marks also inject into
the nearby frozen cut vertices. -/
theorem card_warmTerminalNearbyFrozenMarks_le
    (z : Z) (d : Fin 2) (R : ℝ) :
    ((activeNear z d R).filter fun i ↦ i ∈ F).card ≤ (frozenNear z d R).card := by
  apply Finset.card_le_card_of_injOn frozenMark
  · intro i hi
    obtain ⟨hi', hiF⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiRoot, _⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hi').1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, hiF, Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩)), ?_⟩
    rw [warmTerminalFrozenMark_position s t r reg clearance cap visitors fill z i hiRoot]
    exact (Finset.mem_filter.mp hi').2
  · intro i _ j _ h
    rw [frozenMark_eq, frozenMark_eq] at h
    exact rootExposedVertex_injective s (Sum.inr.inj h)

set_option maxHeartbeats 1600000 in
/-- On a positive actual diagonal branch, the excluded cut positions
near the incoming anchor have a bound using the original physical caps.
The fitted frozen pins are supplied by the root-removed physical prior. -/
theorem card_warmTerminalNearbyEndpointExclusions_le
    (z : Z) (ξ : Torus L) (d : Fin 2) (q : ℝ) (hPos : (branch ξ q z).toReal ≠ 0)
    (hFit : s.OpenRootFrozenPiecePinsFit t 0 0 r reg clearance cap visitors fill z)
    {R : ℝ} (hr : 0 < r) (hR : R ≤ r) :
    (((s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill z).filter fun j ↦
      torusDistance L (s.rootRecordAnchor t d z)
        (s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill z j) ≤ 7 * R)).card ≤
      4 * visitors + cap := by
  let w := fun x : s.PhysicalFreezeVertex ↦
    torusDistance L (s.rootRecordAnchor t d z) ((H z).vertexPosition x) ≤ 7 * R
  let V := fun i ↦ s.warmTerminalFrozenEndpointVertices t r reg clearance cap visitors fill z i
  let frozen := ((V 0) ∪ (V 1)).filter w
  let active := activeNear z d R
  have hF := s.card_warmTerminalNearbyFrozenVertices_le t r reg clearance cap visitors fill v z ξ d
    (s.openRootTestedArmMass_ne_zero_of_branch t r reg clearance cap visitors fill v z ξ q hPos (rootArm d)) hFit hr hR
  have hFrozen : frozen.card ≤ 2 * visitors := by
    apply (Finset.card_le_card (t := frozenNear z d R) ?_).trans hF
    intro p hp
    obtain ⟨hpV, hpNear⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_union.mp hpV).elim (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1), hpNear⟩
  have hActiveFrozen : (active.filter fun i ↦ i ∈ F).card ≤ 2 * visitors :=
    (s.card_warmTerminalNearbyFrozenMarks_le t r reg clearance cap visitors fill z d R).trans hF
  have hActiveFree : (active.filter fun i ↦ i ∉ F).card ≤ cap :=
    s.card_warmTerminalNearbySurvivingMarks_le t r reg clearance cap visitors fill v z ξ d q hPos hr hR
  have hEq : ((s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill z).filter fun j ↦
      torusDistance L (s.rootRecordAnchor t d z)
        (s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill z j) ≤ 7 * R) =
      frozen.disjSum active := by
    ext j
    cases j
    · constructor
      · intro h
        obtain ⟨hId, hDist⟩ := Finset.mem_filter.mp h
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mp hId, hDist⟩)
      · intro h
        obtain ⟨hId, hDist⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)
        exact Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mpr hId, hDist⟩
    · constructor
      · intro h
        obtain ⟨hId, hDist⟩ := Finset.mem_filter.mp h
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp hId, hDist⟩)
      · intro h
        obtain ⟨hId, hDist⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h)
        exact Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr hId, hDist⟩
  rw [hEq, Finset.card_disjSum, ← Finset.card_filter_add_card_filter_not (fun i ↦ i ∈ F)]
  omega

end
end BoseEinstein.OpenArmWholePeriodStitch

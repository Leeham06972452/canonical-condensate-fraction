import BoseEinstein.OpenArmWholePeriodOpenUnaryDirect

/-! The original clipped paths and visiting frozen pieces of a reopened unary arm. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private freezePieceOwner readFreezePiece freezeHalfPiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private physicalLift from BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "h" => s.halfTime.val
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F ends fill
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "pin" => s.openRootAcceptedPins t x y
local notation "recorded" => openRootRecordedSample s t x y fill
local notation "H" => s.physicalFreezeSampledLayout r u clearance cap visitors

/-- The lifted physical path inspected by the freeze rule, including the
exact chronological clip when the piece belongs to a frozen arm. -/
def openRootUnaryFrozenPath (z : Z) (p : s.PhysicalFreezePiece) : C(Time, Fin 3 → ℝ) :=
  s.physicalFreezePath (recorded z) p

omit [Fintype s.Exterior] in
/-- The physical interaction and the later freeze test read the same path
from precisely the same frozen or exterior record. -/
theorem physicalFreezeHalfPieces_path_of_frozen (z : Z) (phase : Bool) (i : Fin b.particles)
    (hf : (s.physicalFreezeHalfPieces F phase).owner i () = none) (a : R → s.FreezeArm) (q : Time) :
    (s.physicalFreezeHalfPieces F phase).path i ()
        (dropExteriorLifts s F (attachFreezeRecord s t.root x F z)) a q 0 =
      localTorusPositionProject b.side
        (s.openRootUnaryFrozenPath t x y fill z (s.edgeIndex.symm (phase, i)) q) := by
  unfold PhysicalPieces.path
  rw [hf]
  change (readFreezePiece s F (s.edgeIndex.symm (phase, i))
      (dropExteriorLifts s F (attachFreezeRecord s t.root x F z), .inl ())) q 0 = _
  change freezePieceOwner s F (s.edgeIndex.symm (phase, i)) = none at hf
  cases hp : s.edgeIndex.symm (phase, i) with
  | inr p => exact openArmPinnedSamplePath_apply b.side h _ _
  | inl p =>
    let l := s.freezeArmIndex.symm p.1
    have hF : l.1 ∈ F := by
      by_contra hF
      simp only [hp, freezePieceOwner, ← show l = s.freezeArmIndex.symm p.1 from rfl, hF, dite_false] at hf
      cases hf
    rw [readFreezePiece, dite_eq_left hF, s.freezeHalfPiece_eq_clock, ContinuousMap.comp_apply,
      openArmPinnedSamplePath_apply]
    simp [openRootUnaryFrozenPath, openRootRecordedSample, physicalFreezePath, splitArmRecord, show
      (s.freezeArmIndex.symm p.1).1 ∈ F from hF,
      physicalLift, dropExteriorLifts, attachFreezeRecord]

/-- The actual frozen-piece collection is exactly the unowned class of
the interaction factorization. -/
theorem mem_openArmFrozenPieceIds_iff_freezePieceOwner_none (d : s.PhysicalFreezeRecords)
    (p : s.PhysicalFreezePiece) :
    p ∈ openArmFrozenPieceIds (H).layout F d ↔ freezePieceOwner s F p = none := by
  cases p with
  | inr e =>
    constructor
    · intro _
      rfl
    · intro _
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  | inl a =>
    simp only [openArmFrozenPieceIds, physicalFreezeSampledLayout, physicalFreezeLayout,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      physicalFreezeExteriorPieces, physicalFreezeArmPieces, Finset.mem_image,
      Sum.inr_ne_inl, exists_false, false_or, Sum.inl.injEq]
    let l := s.freezeArmIndex.symm a.1
    have hl : s.freezeArmIndex l = a.1 := s.freezeArmIndex.apply_symm_apply a.1
    constructor
    · rintro ⟨i, hi, d, j, hPair⟩
      have hID := congrArg Prod.fst hPair
      have he : (i,d) = l := (s.freezeArmIndex.injective (hID.trans hl.symm))
      have hF : l.1 ∈ F := (congrArg Prod.fst he) ▸ hi
      simp [freezePieceOwner, ← show l = s.freezeArmIndex.symm a.1 from rfl, hF]
    · intro hOwner
      have hF : l.1 ∈ F := by
        by_contra hF
        simp only [freezePieceOwner, ← show l = s.freezeArmIndex.symm a.1 from rfl, hF, dite_false] at hOwner
        cases hOwner
      exact ⟨l.1,hF,l.2,a.2,Prod.ext hl rfl⟩

/-- The original local counting rule restricts to frozen pieces visiting
the 12r torus ball about the true crossed arm anchor. -/
def openRootUnaryVisitors (z : Z) (j : R) : Finset s.PhysicalFreezePiece :=
  (openArmFrozenPieceIds (H).layout F (recorded z).2).filter fun p ↦
    ∃ q : Time, torusDistance b.side ((pin z j).1 0)
      (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z p q)) < 12 * r

private theorem openRootUnaryVisits_iff (z : Z) (j : R) (a : s.FreezeArm)
    (ha : openArmPhysicalAnchor b.side a = (pin z j).1 0) (p : s.PhysicalFreezePiece) :
    ((H).context (recorded z)).visits a p ↔
      ∃ q : Time, torusDistance b.side ((pin z j).1 0)
        (localTorusPositionProject b.side (s.openRootUnaryFrozenPath t x y fill z p q)) < 12 * r := by
  change (∃ q ∈ Icc 0 h, torusDistance b.side (openArmPhysicalAnchor b.side a)
    (localTorusPositionProject b.side
      (s.openRootUnaryFrozenPath t x y fill z p (openArmElapsedClock h q))) < 12 * r) ↔ _
  rw [ha]
  constructor
  · rintro ⟨q, _, hq⟩
    exact ⟨_, hq⟩
  · rintro ⟨q, hq⟩
    have hqTime : h * (q : ℝ) ∈ Icc 0 h :=
      ⟨mul_nonneg s.halfTime.property.le q.property.1, by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left q.property.2 s.halfTime.property.le⟩
    refine ⟨_, hqTime, ?_⟩
    have hClock : openArmElapsedClock h (h * (q : ℝ)) = q := by
      apply Subtype.ext
      rw [openArmElapsedClock_val s.halfTime.property hqTime, mul_comm,
        mul_div_cancel_right₀ _ s.halfTime.property.ne']
    rwa [hClock]

/-- Positivity of the actual tested law gives the exact, particle-independent
visitor cap and the regularity of those very clipped physical paths. -/
theorem openRootUnaryVisitors_card_regular (z : Z) (j : R) (hNZ : tested j z univ ≠ 0) :
    (s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j).card ≤ visitors ∧
      ∀ p ∈ s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j,
        RegularPiece u
          (fun q ↦ (WithLp.toLp 2 (s.openRootUnaryFrozenPath t x y fill z p
            (openArmElapsedClock h q)) : Position)) (Icc 0 h) := by
  obtain ⟨a, ha, _, hAnchor⟩ :=
    s.exists_openRootAllowed_fitted t v x y r u clearance cap visitors fill z j hNZ
  let D := recorded z
  let C := (H).context D
  let P := openArmFrozenPieceIds (H).layout F D.2
  let V := openArmFrozenVertexIds (H).layout F D.2
  let a' := (a, ends z.1 j.val.1 j.val.2)
  have hPass : ¬ C.laterArmBad P V j.val.1 j.val.2 a' := (ha (Finset.mem_univ _)).2
  have hEq : P.filter (C.visits a) = s.openRootUnaryVisitors t x y r u clearance cap visitors fill z j := by
    ext p
    rw [Finset.mem_filter, openRootUnaryVisitors, Finset.mem_filter]
    exact and_congr_right (fun _ ↦ s.openRootUnaryVisits_iff t x y r u clearance cap visitors fill z j a hAnchor p)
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

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.OpenArmFreezePhysicalFactors
import BoseEinstein.OpenArmPinnedChain
import BoseEinstein.MarkedSegmentWholePeriodExtraction

/-! # Physical whole-period piece coordinates for freezing -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

namespace MarkedSegment

private theorem continuous_openArmChainPieceTime (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (i : Fin (lengths.length + 1)) :
    Continuous (openArmChainPieceTime last lengths i) := by
  induction lengths with
  | nil => exact continuous_id
  | cons first tail ih =>
    let r := openArmChainDuration last tail
    let u := subperiodCutTime first.val r.val first.property r.property
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (prefixTime u).continuous
    · exact (suffixTime u).continuous.comp (ih j)

/-- Chronological elementary time read on the full anchor-to-mark arm.
The outgoing arm is traversed in reverse. -/
def wholePeriodPinnedPieceClock {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (a : Bool × Fin (halfPieces k)) : C(Time, Time) :=
  let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
  let i := a.2.cast (wholeArmPinnedLengths_length hβ k).symm
  ⟨fun s ↦ openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i
      (if a.1 then s else reverseTime s),
    (continuous_openArmChainPieceTime d (wholeArmPinnedLengths hβ k) i).comp (by
      rcases a with ⟨incoming, a⟩
      cases incoming
      · exact reverseTime.continuous
      · exact continuous_id)⟩

/-- Cut one full pinned arm and orient the piece in the original leg direction. -/
def wholePeriodPinnedPiece (L : SideLength) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (a : Bool × Fin (halfPieces k)) (ω : ConfigurationPath 1 L) : ConfigurationPath 1 L :=
  ω.comp (wholePeriodPinnedPieceClock hβ k a)

theorem measurable_wholePeriodPinnedPiece (L : SideLength) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (a : Bool × Fin (halfPieces k)) : Measurable (wholePeriodPinnedPiece L hβ k a) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval ((wholePeriodPinnedPieceClock hβ k a).continuous.comp continuous_snd)

theorem wholePeriodPinnedPiece_apply_chainCut (L : SideLength) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (a : Bool × Fin (halfPieces k)) (ω : ConfigurationPath 1 L) (s : Time) :
    let d : {t : ℝ // 0 < t} := ⟨β / 2, by positivity⟩
    let lengths := wholeArmPinnedLengths hβ k
    let i := a.2.cast (wholeArmPinnedLengths_length hβ k).symm
    wholePeriodPinnedPiece L hβ k a ω s =
      openArmChainPiece ⟨1, L⟩ lengths.length (openArmChainCut ⟨1, L⟩ d lengths ω) i
        (if a.1 then s else reverseTime s) := by
  intro d lengths i
  exact (openArmChainPiece_apply_cut ⟨1, L⟩ d lengths ω i (if a.1 then s else reverseTime s)).symm

/-- The pinned arm clock agrees exactly with the chronological segment clock. -/
theorem wholePeriodPinnedPieceClock_eq_slotClock {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (a : Bool × Fin (halfPieces k)) (s : Time) :
    let duration := (halfPieces k : ℝ) * (β / 2)
    let elapsed := duration * (wholePeriodPinnedPieceClock hβ k a s : ℝ)
    (if a.1 then -duration + elapsed else duration - elapsed) =
      wholeCutTime β k (wholeArmPieceIndex k a).val + (s : ℝ) * (β / 2) := by
  intro duration elapsed
  rcases a with ⟨incoming, i⟩
  have h := wholeArmPinnedPieceTime_eq_slotClock hβ k incoming i (if incoming then s else reverseTime s)
  cases incoming
  · have hRev : (reverseTime s : ℝ) = 1 - (s : ℝ) := rfl
    have hCancel : 1 - (reverseTime s : ℝ) = (s : ℝ) := by rw [hRev]; ring
    simpa only [Bool.false_eq_true, ite_false, hCancel, elapsed, duration, wholePeriodPinnedPieceClock,
      ContinuousMap.coe_mk] using h
  · exact h

/-- The start or midpoint of the original normalized leg. -/
def wholePeriodMidpoint : Time := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The chronological cut on an original leg. The `true` slot is its first half. -/
def wholePeriodPhysicalCut (first : Bool) : OpenArmCutInterval :=
  if first then ⟨0, wholePeriodMidpoint, by change (0 : ℝ) < 1 / 2; norm_num⟩
  else ⟨wholePeriodMidpoint, 1, by change (1 : ℝ) / 2 < 1; norm_num⟩

theorem wholePeriodPhysicalCut_globalTime (β : ℝ) (phase : Bool) (s : Time) :
    β * ((wholePeriodPhysicalCut phase).globalTime s : ℝ) =
      (if phase then 0 else β / 2) + (s : ℝ) * (β / 2) := by
  cases phase
  · change β * (1 / 2 + (1 - 1 / 2) * (s : ℝ)) = β / 2 + (s : ℝ) * (β / 2)
    ring
  · change β * (0 + (1 / 2 - 0) * (s : ℝ)) = 0 + (s : ℝ) * (β / 2)
    ring

/-- The normalized cut clock is the physical address on the original leg. -/
theorem wholePeriodPhysicalCut_time_eq_pieceAddress {ι : Type*} (β : ℝ) (σ : Equiv.Perm ι)
    (k : ℕ) (x : ι) (n : ℕ) (s : Time) :
    β * ((wholePeriodPhysicalCut (wholePeriodPieceSlot σ k x n).1).globalTime s : ℝ) =
      (wholePieceLegTimeAddress β σ k x n ((s : ℝ) * (β / 2))).2 := by
  rw [wholePeriodPhysicalCut_globalTime]
  exact wholePeriodPhysicalHalfPath_wholePeriodPieceSlot (fun _ t ↦ t) β σ k x n _

/-- The read parameter on a pinned arm is at the phase of the corresponding
original leg and physical cut. -/
theorem wholePeriodPinnedPieceClock_equalPhase_originalLeg {ι : Type*} {β : ℝ} (hβ : 0 < β)
    (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (a : Bool × Fin (halfPieces k)) (s : Time) :
    let n := (wholeArmPieceIndex k a).val
    let duration := (halfPieces k : ℝ) * (β / 2)
    let elapsed := duration * (wholePeriodPinnedPieceClock hβ k a s : ℝ)
    EqualPhase β (if a.1 then -duration + elapsed else duration - elapsed)
      (β * ((wholePeriodPhysicalCut (wholePeriodPieceSlot σ k x n).1).globalTime s : ℝ)) := by
  intro n duration elapsed
  have hTime : (if a.1 then -duration + elapsed else duration - elapsed) =
      wholeCutTime β k n + (s : ℝ) * (β / 2) := wholePeriodPinnedPieceClock_eq_slotClock hβ k a s
  rw [hTime, wholePeriodPhysicalCut_time_eq_pieceAddress]
  exact wholePieceLegTimeAddress_equalPhase β σ k x n ((s : ℝ) * (β / 2))

theorem wholePeriodPhysicalCut_cover (s : Time) : ∃! phase, s ∈ (wholePeriodPhysicalCut phase).owned := by
  have hMidZero : wholePeriodMidpoint ≠ 0 := by
    intro h
    have h' : (1 : ℝ) / 2 = 0 := congrArg Subtype.val h
    norm_num at h'
  have hFirst : (wholePeriodPhysicalCut true).owned = Icc 0 wholePeriodMidpoint := by
    simp [wholePeriodPhysicalCut, OpenArmCutInterval.owned, OpenArmCutInterval.whole]
  have hSecond : (wholePeriodPhysicalCut false).owned = Ioc wholePeriodMidpoint 1 := by
    simp [wholePeriodPhysicalCut, OpenArmCutInterval.owned, hMidZero]
  by_cases hs : s ≤ wholePeriodMidpoint
  · refine ⟨true, ?_, ?_⟩
    · change s ∈ (wholePeriodPhysicalCut true).owned
      rw [hFirst]
      exact ⟨s.property.1, hs⟩
    · intro phase h
      cases phase
      · rw [hSecond] at h
        exact (h.1.not_ge hs).elim
      · rfl
  · refine ⟨false, ?_, ?_⟩
    · change s ∈ (wholePeriodPhysicalCut false).owned
      rw [hSecond]
      exact ⟨lt_of_not_ge hs, s.property.2⟩
    · intro phase h
      cases phase
      · rfl
      · rw [hFirst] at h
        exact (hs h.2).elim

/-- Join the two original chronological halves along their shared midpoint. -/
def wholePeriodJoinHalves {L : SideLength} (first last : ConfigurationPath 1 L)
    (hMid : first 1 = last 0) : ConfigurationPath 1 L :=
  let p : Path (first 0) (first 1) := ⟨first, rfl, rfl⟩
  let q : Path (first 1) (last 1) := ⟨last, hMid.symm, rfl⟩
  (p.trans q).toContinuousMap

theorem wholePeriodJoinHalves_apply_cut {L : SideLength} (first last : ConfigurationPath 1 L)
    (hMid : first 1 = last 0) (phase : Bool) (s : Time) :
    wholePeriodJoinHalves first last hMid ((wholePeriodPhysicalCut phase).globalTime s) =
      if phase then first s else last s := by
  let p : Path (first 0) (first 1) := ⟨first, rfl, rfl⟩
  let q : Path (first 1) (last 1) := ⟨last, hMid.symm, rfl⟩
  let u := (wholePeriodPhysicalCut phase).globalTime s
  have hTime : (u : ℝ) = (if phase then 0 else (1 : ℝ) / 2) + (s : ℝ) * (1 / 2) := by
    simpa only [one_mul] using wholePeriodPhysicalCut_globalTime 1 phase s
  change (p.trans q) u = _
  rw [Path.trans_apply]
  cases phase
  · simp only [Bool.false_eq_true, ite_false] at hTime ⊢
    split
    · rename_i hU
      have hs0 : (s : ℝ) = 0 := by linarith only [hU, hTime, s.property.1]
      have hs : s = 0 := Subtype.ext hs0
      change first _ = last s
      rw [hs]
      refine (congrArg first ?_).trans hMid
      apply Subtype.ext
      change 2 * (u : ℝ) = 1
      linarith only [hTime, hs0]
    · change last _ = last s
      apply congrArg last
      apply Subtype.ext
      change 2 * (u : ℝ) - 1 = (s : ℝ)
      linarith only [hTime]
  · simp only [ite_true, zero_add] at hTime ⊢
    have hu : (u : ℝ) ≤ (1 : ℝ) / 2 := by linarith only [hTime, s.property.2]
    rw [dite_eq_left hu]
    change first _ = first s
    apply congrArg first
    apply Subtype.ext
    change 2 * (u : ℝ) = (s : ℝ)
    linarith only [hTime]

/-- Assemble the original labelled period from compatible physical half-edge paths. -/
def wholePeriodJoinPhysicalPaths (b : Box) (records : Bool × Fin b.particles → ConfigurationPath 1 b.side)
    (hMid : ∀ i, records (true, i) 1 = records (false, i) 0) : ConfigurationPath b.particles b.side :=
  ContinuousMap.pi (fun i ↦
    let path := wholePeriodJoinHalves (records (true, i)) (records (false, i)) (hMid i)
    ⟨fun s ↦ path s 0, (continuous_apply 0).comp path.continuous⟩)

/-- Cutting the assembled period recovers every physical half-edge exactly. -/
theorem wholePeriodPhysicalCut_piecePath_join (b : Box)
    (records : Bool × Fin b.particles → ConfigurationPath 1 b.side)
    (hMid : ∀ i, records (true, i) 1 = records (false, i) 0) (i : Fin b.particles) (phase : Bool) :
    (wholePeriodPhysicalCut phase).piecePath b i (wholePeriodJoinPhysicalPaths b records hMid) = records (phase, i) := by
  apply ContinuousMap.ext
  intro s
  funext j
  rw [Fin.eq_zero j, OpenArmCutInterval.piecePath_apply]
  change wholePeriodJoinHalves (records (true, i)) (records (false, i)) (hMid i)
    ((wholePeriodPhysicalCut phase).globalTime s) 0 = records (phase, i) s 0
  rw [wholePeriodJoinHalves_apply_cut]
  cases phase <;> rfl

end MarkedSegment

namespace OpenArmFreezeContext

open MarkedSegment

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω]

/-- An assignment sends a new name to the old arm. The frozen record
indexes incoming as side zero and outgoing as side one. -/
def wholePeriodAssignedArm {S : Finset (Fin b.particles)}
    (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles)))
    (oldMark : (S : Set (Fin b.particles))) (incoming : Bool) : Fin b.particles × Fin 2 :=
  (((assignment incoming).symm oldMark).val, if incoming then 0 else 1)

private abbrev WholePeriodSlot (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (S : Finset (Fin b.particles)) :=
  ((↥(S : Set (Fin b.particles)) × (Bool × Fin (halfPieces k))) ⊕
    ↥(wholePeriodExteriorSlots σ k (S : Set (Fin b.particles))))

private def wholePeriodPhysicalOwner {σ : Equiv.Perm (Fin b.particles)} {k : ℕ}
    {S : Finset (Fin b.particles)} (F : Finset (Fin b.particles))
    (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles))) :
    WholePeriodSlot σ k S → Option (RemainingArm F)
  | .inr _ => none
  | .inl p =>
    let j := wholePeriodAssignedArm assignment p.1 p.2.1
    if hj : j.1 ∈ F then none else some ⟨j, hj⟩

private def readWholePeriodPhysicalSlot {σ : Equiv.Perm (Fin b.particles)} {k : ℕ}
    {S : Finset (Fin b.particles)} (F : Finset (Fin b.particles))
    (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles))) {β : ℝ} (hβ : 0 < β)
    (exterior : Ω → wholePeriodExteriorSlots σ k (S : Set (Fin b.particles)) → ConfigurationPath 1 b.side) :
    WholePeriodSlot σ k S →
      ((Ω × (FrozenArm F → ConfigurationPath 1 b.side)) × (Unit ⊕ ConfigurationPath 1 b.side)) →
        ConfigurationPath 1 b.side
  | .inr p, z => exterior z.1.1 p
  | .inl p, z =>
    let j := wholePeriodAssignedArm assignment p.1 p.2.1
    if hj : j.1 ∈ F then wholePeriodPinnedPiece b.side hβ k p.2 (z.1.2 ⟨j, hj⟩)
    else z.2.elim (fun _ ↦ ContinuousMap.const Time 0) (wholePeriodPinnedPiece b.side hβ k p.2)

private theorem measurable_readWholePeriodPhysicalSlot {σ : Equiv.Perm (Fin b.particles)} {k : ℕ}
    {S : Finset (Fin b.particles)} (F : Finset (Fin b.particles))
    (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles))) {β : ℝ} (hβ : 0 < β)
    {exterior : Ω → wholePeriodExteriorSlots σ k (S : Set (Fin b.particles)) → ConfigurationPath 1 b.side}
    (hExterior : Measurable exterior) (p : WholePeriodSlot σ k S) :
    Measurable (readWholePeriodPhysicalSlot F assignment hβ exterior p) := by
  rcases p with p | p
  · unfold readWholePeriodPhysicalSlot
    dsimp only
    split
    · exact (measurable_wholePeriodPinnedPiece b.side hβ k p.2).comp
        ((measurable_pi_apply _).comp measurable_fst.snd)
    · exact (measurable_const.sumElim (measurable_wholePeriodPinnedPiece b.side hβ k p.2)).comp measurable_snd
  · exact (measurable_pi_apply p).comp (hExterior.comp measurable_fst.fst)

/-- An original physical half-edge is determined by its exterior record, by
its recorded frozen arm, or by exactly one surviving arm. -/
def wholePeriodPhysicalPieces {σ : Equiv.Perm (Fin b.particles)} {k : ℕ} {mark : Fin b.particles → Bool}
    {S : Finset (Fin b.particles)} (hEligible : ∀ x ∈ S, Eligible σ (halfPieces k) mark x)
    (F : Finset (Fin b.particles)) (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles)))
    {β : ℝ} (hβ : 0 < β)
    {exterior : Ω → wholePeriodExteriorSlots σ k (S : Set (Fin b.particles)) → ConfigurationPath 1 b.side}
    (hExterior : Measurable exterior) : PhysicalPieces (b := b) F (ConfigurationPath 1 b.side) Ω (fun _ ↦ Bool) where
  owner i phase := wholePeriodPhysicalOwner F assignment ((wholePeriodExtractSlots hEligible).symm (phase, i))
  read i phase := readWholePeriodPhysicalSlot F assignment hβ exterior
    ((wholePeriodExtractSlots hEligible).symm (phase, i))
  read_measurable i phase := measurable_readWholePeriodPhysicalSlot F assignment hβ hExterior
    ((wholePeriodExtractSlots hEligible).symm (phase, i))

section Read

variable {σ : Equiv.Perm (Fin b.particles)} {k : ℕ} {mark : Fin b.particles → Bool}
  {S : Finset (Fin b.particles)} (hEligible : ∀ x ∈ S, Eligible σ (halfPieces k) mark x)
  (F : Finset (Fin b.particles)) (assignment : Bool → Equiv.Perm (S : Set (Fin b.particles)))
  {β : ℝ} (hβ : 0 < β)
  {exterior : Ω → wholePeriodExteriorSlots σ k (S : Set (Fin b.particles)) → ConfigurationPath 1 b.side}
  (hExterior : Measurable exterior)

/-- An exterior half-edge is read from the exposed data alone. -/
theorem wholePeriodPhysicalPieces_path_exterior
    (p : wholePeriodExteriorSlots σ k (S : Set (Fin b.particles)))
    (z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)) (y : RemainingArm F → ConfigurationPath 1 b.side) :
    (wholePeriodPhysicalPieces hEligible F assignment hβ hExterior).path p.val.2 p.val.1 z y = exterior z.1 p := by
  have hSlot : (wholePeriodExtractSlots hEligible).symm (p.val.1, p.val.2) = Sum.inr p :=
    (Equiv.symm_apply_eq (wholePeriodExtractSlots hEligible)).2 rfl
  unfold PhysicalPieces.path wholePeriodPhysicalPieces
  dsimp only
  rw [hSlot]
  rfl

/-- Read an arm slot from its exact frozen or remaining arm coordinate. -/
theorem wholePeriodPhysicalPieces_path_arm
    (p : ↥(S : Set (Fin b.particles)) × (Bool × Fin (halfPieces k)))
    (z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)) (y : RemainingArm F → ConfigurationPath 1 b.side) :
    let slot := wholePeriodArmSlot σ k (S : Set (Fin b.particles)) p
    let j := wholePeriodAssignedArm assignment p.1 p.2.1
    (wholePeriodPhysicalPieces hEligible F assignment hβ hExterior).path slot.2 slot.1 z y =
      wholePeriodPinnedPiece b.side hβ k p.2 (if h : j.1 ∈ F then z.2 ⟨j, h⟩ else y ⟨j, h⟩) := by
  intro slot j
  have hSlot : (wholePeriodExtractSlots hEligible).symm (slot.1, slot.2) = Sum.inl p :=
    (Equiv.symm_apply_eq (wholePeriodExtractSlots hEligible)).2 rfl
  unfold PhysicalPieces.path wholePeriodPhysicalPieces
  dsimp only
  rw [hSlot]
  by_cases h : j.1 ∈ F <;> simp [wholePeriodPhysicalOwner, readWholePeriodPhysicalSlot, j, h]

/-- A surviving piece has precisely the owner given by the side assignment. -/
theorem wholePeriodPhysicalPieces_owner_arm
    (p : ↥(S : Set (Fin b.particles)) × (Bool × Fin (halfPieces k))) :
    let slot := wholePeriodArmSlot σ k (S : Set (Fin b.particles)) p
    let j := wholePeriodAssignedArm assignment p.1 p.2.1
    (wholePeriodPhysicalPieces hEligible F assignment hβ hExterior).owner slot.2 slot.1 =
      if h : j.1 ∈ F then none else some ⟨j, h⟩ := by
  intro slot j
  have hSlot : (wholePeriodExtractSlots hEligible).symm (slot.1, slot.2) = Sum.inl p :=
    (Equiv.symm_apply_eq (wholePeriodExtractSlots hEligible)).2 rfl
  unfold wholePeriodPhysicalPieces
  dsimp only
  rw [hSlot]
  rfl

end Read

/-- Assemble a labelled period from exactly the paths read by the freezing
branch, provided the recorded or pinned halves meet at every midpoint. -/
def wholePeriodRebuildPhysicalPath {F : Finset (Fin b.particles)}
    (pieces : PhysicalPieces (b := b) F (ConfigurationPath 1 b.side) Ω (fun _ ↦ Bool))
    (z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)) (y : RemainingArm F → ConfigurationPath 1 b.side)
    (hMid : ∀ i, pieces.path i true z y 1 = pieces.path i false z y 0) :
    ConfigurationPath b.particles b.side :=
  wholePeriodJoinPhysicalPaths b (fun p ↦ pieces.path p.2 p.1 z y) hMid

/-- The reconstructed period supplies the exact `hRead` equation used by
the physical interaction factorization. -/
theorem wholePeriodPhysicalCut_piecePath_rebuild {F : Finset (Fin b.particles)}
    (pieces : PhysicalPieces (b := b) F (ConfigurationPath 1 b.side) Ω (fun _ ↦ Bool))
    (z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)) (y : RemainingArm F → ConfigurationPath 1 b.side)
    (hMid : ∀ i, pieces.path i true z y 1 = pieces.path i false z y 0) (i : Fin b.particles) (phase : Bool) :
    (wholePeriodPhysicalCut phase).piecePath b i (wholePeriodRebuildPhysicalPath pieces z y hMid) =
      pieces.path i phase z y :=
  wholePeriodPhysicalCut_piecePath_join b (fun p ↦ pieces.path p.2 p.1 z y) hMid i phase

/-- In whole-period coordinates the physical interaction factors exactly
into recorded, single-arm and mutual-arm factors. -/
theorem wholePeriodRebuildPhysicalPath_weight_eq_factors {F : Finset (Fin b.particles)}
    (pieces : PhysicalPieces (b := b) F (ConfigurationPath 1 b.side) Ω (fun _ ↦ Bool))
    (interaction : Interaction) {β : ℝ} (hβ : 0 ≤ β)
    (z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)) (y : RemainingArm F → ConfigurationPath 1 b.side)
    (hMid : ∀ i, pieces.path i true z y 1 = pieces.path i false z y 0) (fill : ConfigurationPath 1 b.side) :
    let cut := fun (_ : Fin b.particles) ↦ wholePeriodPhysicalCut
    interactionPathWeight b interaction β (wholePeriodRebuildPhysicalPath pieces z y hMid) =
      (∏ j, pieces.factor cut interaction β (.inr (.inl j)) z (fun _ ↦ y j)) *
      (pieces.factor cut interaction β (.inl ()) z (fun _ ↦ fill) *
        ∏ e, pieces.factor cut interaction β (.inr (.inr e)) z y) := by
  intro cut
  convert! pieces.interactionPathWeight_eq_factors cut interaction hβ
    (fun _ s ↦ wholePeriodPhysicalCut_cover s) _ z y fill
    (fun i phase ↦ wholePeriodPhysicalCut_piecePath_rebuild pieces z y hMid i phase) using 1
  congr!

end OpenArmFreezeContext

end
end BoseEinstein

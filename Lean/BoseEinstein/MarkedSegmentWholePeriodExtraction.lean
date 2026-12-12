import BoseEinstein.MarkedSegmentWholePeriodCut
import BoseEinstein.MarkedSegmentWholePeriodRelinking

/-!
# Extracting and reassembling exterior and arm records

Each original elementary half-period is either in the exterior or in a
unique arm slot of a selected eligible mark. Relinking leaves all exterior
edges, including frozen eligible segments, and all interior arm edges fixed.
-/

namespace BoseEinstein.MarkedSegment

open Set

variable {ι : Type*}

private def wholePeriodCutVertex (q : ℕ × ι) : Bool × ι :=
  (decide (q.1 ≠ 0), q.2)

/-- The physical phase and original leg label of a segment slot. -/
def wholePeriodPieceSlot (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) : Bool × ι :=
  wholePeriodCutVertex (wholeCut σ k x n)

@[simp] theorem wholePeriodPieceSlot_center (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    wholePeriodPieceSlot σ k x (halfPieces k) = (true, x) := by
  simp [wholePeriodPieceSlot, wholePeriodCutVertex]

@[simp] theorem wholePeriodPieceSlot_before_center (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    wholePeriodPieceSlot σ k x (halfPieces k - 1) = (false, σ.symm x) := by
  have hAdd : halfPieces k - 1 + 1 = halfPieces k := by unfold halfPieces; omega
  have hPhase : (wholeCut σ k x (halfPieces k - 1)).1 = 0 := by
    change (halfPieces k - 1) % 2 = 0
    unfold halfPieces
    omega
  have hStep := nextHalfCut_wholeCut σ k x (halfPieces k - 1)
  rw [hAdd, wholeCut_center] at hStep
  have hLeg : σ (wholeCut σ k x (halfPieces k - 1)).2 = x := by
    simpa only [nextHalfCut, hPhase, ite_true] using congrArg Prod.snd hStep
  have hLabel : (wholeCut σ k x (halfPieces k - 1)).2 = σ.symm x := by
    exact (σ.symm_apply_apply _).symm.trans (congrArg σ.symm hLeg)
  simp [wholePeriodPieceSlot, wholePeriodCutVertex, hPhase, hLabel]

theorem originalWholePeriodEdge_wholePeriodPieceSlot (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) :
    originalWholePeriodEdge σ (wholePeriodPieceSlot σ k x n) =
      (wholePeriodPieceSlot σ k x n, wholePeriodPieceSlot σ k x (n + 1)) := by
  refine Prod.ext rfl ?_
  change wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι)
    (wholePeriodCutVertex (wholeCut σ k x n)) = wholePeriodCutVertex (wholeCut σ k x (n + 1))
  rw [← nextHalfCut_wholeCut]
  by_cases h : (wholeCut σ k x n).1 = 0 <;>
    simp [wholePeriodHalfStep, wholePeriodCutVertex, nextHalfCut, h]

theorem wholePeriodPhysicalHalfPath_wholePeriodPieceSlot {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) (u : ℝ) :
    wholePeriodPhysicalHalfPath γ β (wholePeriodPieceSlot σ k x n) u = wholePiecePath γ β σ k x n u := by
  by_cases h : (wholeCut σ k x n).1 = 0 <;>
    simp [wholePeriodPhysicalHalfPath, wholePeriodPieceSlot, wholePeriodCutVertex, wholePiecePath, h]

private theorem eq_of_wholePeriodPieceSlot_eq {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {x y : ι} {n m : ℕ} (hx : Eligible σ (halfPieces k) mark x) (hy : Eligible σ (halfPieces k) mark y)
    (hn : n < 2 * halfPieces k) (hm : m < 2 * halfPieces k)
    (h : wholePeriodPieceSlot σ k x n = wholePeriodPieceSlot σ k y m) : x = y ∧ n = m := by
  have hPhase : n % 2 ≠ 0 ↔ m % 2 ≠ 0 := by
    have hDecide := Bool.eq_iff_iff.mp (congrArg Prod.fst h)
    change decide (n % 2 ≠ 0) = true ↔ decide (m % 2 ≠ 0) = true at hDecide
    exact ⟨fun hn ↦ of_decide_eq_true (hDecide.mp (decide_eq_true hn)),
      fun hm ↦ of_decide_eq_true (hDecide.mpr (decide_eq_true hm))⟩
  have hTag : n % 2 = m % 2 := by omega
  have hLabel := congrArg (fun p : Bool × ι ↦ p.2) h
  exact eq_of_wholeCut_eq hx hy hn.le hm.le (Prod.ext hTag hLabel)

/-- Identify one outward-indexed piece of an arm of a selected mark. -/
def wholePeriodArmSlot (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (p : active × (Bool × Fin (halfPieces k))) : Bool × ι :=
  wholePeriodPieceSlot σ k p.1.val (wholeArmPieceIndex k p.2)

theorem wholePeriodArmSlot_injective {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) :
    Function.Injective (wholePeriodArmSlot σ k active) := by
  intro p q h
  obtain ⟨hCenter, hSlot⟩ := eq_of_wholePeriodPieceSlot_eq (hActive _ p.1.property)
    (hActive _ q.1.property) (wholeArmPieceIndex k p.2).isLt (wholeArmPieceIndex k q.2).isLt h
  exact Prod.ext (Subtype.ext hCenter) ((wholeArmPieceIndex_bijective k).1 (Fin.ext hSlot))

/-- The elementary pieces outside the selected arm windows. -/
def wholePeriodExteriorSlots (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι) : Set (Bool × ι) :=
  (Set.range (wholePeriodArmSlot σ k active))ᶜ

/-- Every physical slot is either exterior or in one specified arm and piece. -/
noncomputable def wholePeriodExtractSlots {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) :
    (active × (Bool × Fin (halfPieces k))) ⊕ wholePeriodExteriorSlots σ k active ≃ Bool × ι := by
  classical
  exact ((Equiv.ofInjective _ (wholePeriodArmSlot_injective hActive)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

/-- Extract a trajectory or other record from each arm slot and each exterior slot.
The inverse puts arbitrary records on the same disjoint slots. -/
noncomputable def wholePeriodSlotRecords {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) (R : Type*) :
    ((Bool × ι) → R) ≃
      ((active × (Bool × Fin (halfPieces k))) → R) × (wholePeriodExteriorSlots σ k active → R) :=
  (Equiv.arrowCongr (wholePeriodExtractSlots hActive).symm (Equiv.refl R)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem wholePeriodSlotRecords_arm {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {R : Type*}
    (records : (Bool × ι) → R) (p : active × (Bool × Fin (halfPieces k))) :
    (wholePeriodSlotRecords hActive R records).1 p = records (wholePeriodArmSlot σ k active p) := rfl

@[simp] theorem wholePeriodSlotRecords_exterior {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {R : Type*}
    (records : (Bool × ι) → R) (p : wholePeriodExteriorSlots σ k active) :
    (wholePeriodSlotRecords hActive R records).2 p = records p.val := rfl

@[simp] theorem wholePeriodSlotRecords_symm_arm {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {R : Type*}
    (records : ((active × (Bool × Fin (halfPieces k))) → R) × (wholePeriodExteriorSlots σ k active → R))
    (p : active × (Bool × Fin (halfPieces k))) :
    (wholePeriodSlotRecords hActive R).symm records (wholePeriodArmSlot σ k active p) = records.1 p := by
  have h := (wholePeriodSlotRecords hActive R).apply_symm_apply records
  simpa only [wholePeriodSlotRecords_arm] using congrArg (fun data ↦ data.1 p) h

@[simp] theorem wholePeriodSlotRecords_symm_exterior {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {R : Type*}
    (records : ((active × (Bool × Fin (halfPieces k))) → R) × (wholePeriodExteriorSlots σ k active → R))
    (p : wholePeriodExteriorSlots σ k active) :
    (wholePeriodSlotRecords hActive R).symm records p.val = records.2 p := by
  have h := (wholePeriodSlotRecords hActive R).apply_symm_apply records
  simpa only [wholePeriodSlotRecords_exterior] using congrArg (fun data ↦ data.2 p) h

private theorem wholePeriodPieceSlot_mem_armRange (σ : Equiv.Perm ι) (k : ℕ) {active : Set ι}
    {x : ι} (hx : x ∈ active) {n : ℕ} (hn : n < 2 * halfPieces k) :
    wholePeriodPieceSlot σ k x n ∈ Set.range (wholePeriodArmSlot σ k active) := by
  obtain ⟨a, ha⟩ := (wholeArmPieceIndex_bijective k).2 ⟨n, hn⟩
  exact ⟨(⟨x, hx⟩, a), congrArg (fun j : Fin (2 * halfPieces k) ↦ wholePeriodPieceSlot σ k x j) ha⟩

/-- The entire window of an unselected eligible mark lies in the extracted exterior. -/
theorem wholePeriodFrozenPiece_mem_exterior {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {x : ι}
    (hx : Eligible σ (halfPieces k) mark x) (hFrozen : x ∉ active) {n : ℕ} (hn : n < 2 * halfPieces k) :
    wholePeriodPieceSlot σ k x n ∈ wholePeriodExteriorSlots σ k active := by
  rintro ⟨p, hp⟩
  have he := eq_of_wholePeriodPieceSlot_eq (hActive _ p.1.property)
    hx (wholeArmPieceIndex k p.2).isLt hn hp
  exact hFrozen (he.1 ▸ p.1.property)

/-- Exterior elementary edges keep both recorded endpoints under the free assignments. -/
theorem relinkedWholePeriodEdge_eq_of_exterior (σ incoming outgoing : Equiv.Perm ι)
    (k : ℕ) {active : Set ι} (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    {p : Bool × ι} (hp : p ∈ wholePeriodExteriorSlots σ k active) :
    relinkedWholePeriodEdge σ incoming outgoing p = originalWholePeriodEdge σ p := by
  rcases p with ⟨b, x⟩
  have hCenter : halfPieces k < 2 * halfPieces k := by unfold halfPieces; omega
  have hBefore : halfPieces k - 1 < 2 * halfPieces k := by omega
  apply relinkedWholePeriodEdge_eq_of_endpoints_outside σ incoming outgoing hIn hOut
  · intro hb hx
    cases b
    · contradiction
    · exact hp (by simpa only [wholePeriodPieceSlot_center] using
        wholePeriodPieceSlot_mem_armRange σ k hx hCenter)
  · intro hb hx
    cases b
    · change σ x ∈ active at hx
      exact hp (by simpa only [wholePeriodPieceSlot_before_center, Equiv.symm_apply_apply] using
        wholePeriodPieceSlot_mem_armRange σ k hx hBefore)
    · contradiction

private theorem wholePeriodPieceSlot_phaseZero_outside_of_ne_center
    {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) {x : ι}
    (hx : Eligible σ (halfPieces k) mark x) {n : ℕ} (hn : n ≤ 2 * halfPieces k) (hne : n ≠ halfPieces k)
    (hPhase : (wholePeriodPieceSlot σ k x n).1 = true) : (wholePeriodPieceSlot σ k x n).2 ∉ active := by
  intro hm
  let y := (wholePeriodPieceSlot σ k x n).2
  have hNonzero : n % 2 ≠ 0 := by
    change decide (n % 2 ≠ 0) = true at hPhase
    exact of_decide_eq_true hPhase
  have hTag : n % 2 = 1 := by omega
  have he : wholeCut σ k x n = wholeCut σ k y (halfPieces k) := by
    rw [wholeCut_center]
    exact Prod.ext hTag rfl
  exact hne (eq_of_wholeCut_eq hx (hActive y hm) hn (by omega) he).2

/-- Every arm piece away from the two attachments at its center keeps both endpoints. -/
theorem relinkedWholePeriodEdge_eq_of_interior {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) (incoming outgoing : Equiv.Perm ι)
    (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    {x : ι} (hx : Eligible σ (halfPieces k) mark x) {n : ℕ} (hn : n < 2 * halfPieces k)
    (hStart : n ≠ halfPieces k) (hEnd : n + 1 ≠ halfPieces k) :
    relinkedWholePeriodEdge σ incoming outgoing (wholePeriodPieceSlot σ k x n) =
      originalWholePeriodEdge σ (wholePeriodPieceSlot σ k x n) := by
  apply relinkedWholePeriodEdge_eq_of_endpoints_outside σ incoming outgoing hIn hOut
  · exact wholePeriodPieceSlot_phaseZero_outside_of_ne_center hActive hx hn.le hStart
  · rw [originalWholePeriodEdge_wholePeriodPieceSlot]
    exact wholePeriodPieceSlot_phaseZero_outside_of_ne_center hActive hx (by omega) hEnd

/-- Exact relinking on every segment slot. The first outgoing piece changes
only its source, the last incoming piece changes only its target, and all
other pieces keep both endpoints. -/
theorem relinkedWholePeriodEdge_wholePeriodPieceSlot {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (incoming outgoing : Equiv.Perm ι)
    (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    {x : ι} (hx : Eligible σ (halfPieces k) mark x) {n : ℕ} (hn : n < 2 * halfPieces k) :
    relinkedWholePeriodEdge σ incoming outgoing (wholePeriodPieceSlot σ k x n) =
      if n = halfPieces k then ((true, outgoing.symm x), (false, x))
      else if n + 1 = halfPieces k then ((false, σ.symm x), (true, incoming.symm x))
      else originalWholePeriodEdge σ (wholePeriodPieceSlot σ k x n) := by
  split
  · rename_i hStart
    simpa only [hStart, wholePeriodPieceSlot_center] using
      relinkedWholePeriodEdge_outgoing σ incoming outgoing x
  · rename_i hStart
    split
    · rename_i hEnd
      have hBefore : n = halfPieces k - 1 := by omega
      simpa only [hBefore, wholePeriodPieceSlot_before_center] using
        relinkedWholePeriodEdge_incoming σ incoming outgoing x
    · rename_i hEnd
      exact relinkedWholePeriodEdge_eq_of_interior hActive incoming outgoing hIn hOut hx hn hStart hEnd

theorem wholePeriodSelectedNames_eligible {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool}
    (selected : Set {x // mark x = true})
    (hSelected : ∀ x ∈ selected, Eligible σ (halfPieces k) mark x.val) :
    ∀ x ∈ wholePeriodSelectedNames mark selected, Eligible σ (halfPieces k) mark x := by
  rintro x ⟨a, ha, rfl⟩
  exact hSelected a ha

/-- The actual lifted arm assignments fix every edge on the exterior list. -/
theorem relinkedWholePeriodEdge_lifted_eq_of_exterior (σ : Equiv.Perm ι) (k : ℕ) (mark : ι → Bool)
    (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) {p : Bool × ι}
    (hp : p ∈ wholePeriodExteriorSlots σ k (wholePeriodSelectedNames mark selected)) :
    relinkedWholePeriodEdge σ (wholePeriodLiftAssignment mark selected incoming)
      (wholePeriodLiftAssignment mark selected outgoing) p = originalWholePeriodEdge σ p :=
  relinkedWholePeriodEdge_eq_of_exterior σ _ _ k
    (fun _ ↦ wholePeriodLiftAssignment_apply_of_notMem mark selected incoming)
    (fun _ ↦ wholePeriodLiftAssignment_apply_of_notMem mark selected outgoing) hp

/-- Reading the stored trajectory from its new source recovers the same
original segment piece at the same elementary time. -/
theorem relinkedWholePeriodHalfPath_wholePeriodPieceSlot {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ incoming outgoing : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) (u : ℝ) :
    relinkedWholePeriodHalfPath γ β outgoing
      (relinkedWholePeriodEdge σ incoming outgoing (wholePeriodPieceSlot σ k x n)).1 u =
      wholePiecePath γ β σ k x n u := by
  rw [relinkedWholePeriodHalfPath_eq, wholePeriodPhysicalHalfPath_wholePeriodPieceSlot]

end BoseEinstein.MarkedSegment

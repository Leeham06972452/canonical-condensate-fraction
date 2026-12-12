import BoseEinstein.MarkedSegmentWholePeriodReassignment

/-!
# Relinking the two half-period steps of every physical leg

An elementary piece keeps its original leg and phase slot. The mark at
its phase-zero endpoint can be renamed by either arm assignment. Midpoint
vertices keep the original leg labels throughout.
-/

namespace BoseEinstein.MarkedSegment

open Set

variable {ι : Type*}

/-- The tag `true` denotes phase zero and `false` denotes the midpoint. -/
def wholePeriodHalfStep (σ incoming outgoing : Equiv.Perm ι) : Equiv.Perm (Bool × ι) where
  toFun p := if p.1 then (false, outgoing p.2) else (true, incoming.symm (σ p.2))
  invFun p := if p.1 then (false, σ.symm (incoming p.2)) else (true, outgoing.symm p.2)
  left_inv := by
    rintro ⟨b, x⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨b, x⟩
    cases b <;> simp

/-- Translate an old endpoint label to its new name, acting only at phase zero. -/
def wholePeriodPhaseZeroRename (assignment : Equiv.Perm ι) : Equiv.Perm (Bool × ι) where
  toFun p := if p.1 then (true, assignment.symm p.2) else p
  invFun p := if p.1 then (true, assignment p.2) else p
  left_inv := by
    rintro ⟨b, x⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨b, x⟩
    cases b <;> simp

/-- The original endpoints of the elementary half-period on a physical leg. -/
def originalWholePeriodEdge (σ : Equiv.Perm ι) (p : Bool × ι) : (Bool × ι) × (Bool × ι) :=
  (p, wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι) p)

/-- The new endpoints of the very same physical piece. The outgoing
assignment relabels its source and the incoming assignment relabels its target. -/
def relinkedWholePeriodEdge (σ incoming outgoing : Equiv.Perm ι) (p : Bool × ι) :
    (Bool × ι) × (Bool × ι) :=
  let edge := originalWholePeriodEdge σ p
  (wholePeriodPhaseZeroRename outgoing edge.1, wholePeriodPhaseZeroRename incoming edge.2)

theorem relinkedWholePeriodEdge_eq_halfStep (σ incoming outgoing : Equiv.Perm ι) (p : Bool × ι) :
    wholePeriodHalfStep σ incoming outgoing (relinkedWholePeriodEdge σ incoming outgoing p).1 =
      (relinkedWholePeriodEdge σ incoming outgoing p).2 := by
  rcases p with ⟨b, x⟩
  cases b <;> simp [wholePeriodHalfStep, wholePeriodPhaseZeroRename, relinkedWholePeriodEdge,
    originalWholePeriodEdge]

theorem relinkedWholePeriodEdge_outgoing (σ incoming outgoing : Equiv.Perm ι) (x : ι) :
    relinkedWholePeriodEdge σ incoming outgoing (true, x) = ((true, outgoing.symm x), (false, x)) :=
  rfl

theorem relinkedWholePeriodEdge_incoming (σ incoming outgoing : Equiv.Perm ι) (x : ι) :
    relinkedWholePeriodEdge σ incoming outgoing (false, σ.symm x) =
      ((false, σ.symm x), (true, incoming.symm x)) := by
  simp [relinkedWholePeriodEdge, originalWholePeriodEdge, wholePeriodHalfStep, wholePeriodPhaseZeroRename]

private theorem wholePeriodPhaseZeroRename_eq_self (assignment : Equiv.Perm ι)
    {active : Set ι} (hFix : ∀ x ∉ active, assignment x = x) {p : Bool × ι}
    (hPhaseZero : p.1 = true → p.2 ∉ active) : wholePeriodPhaseZeroRename assignment p = p := by
  rcases p with ⟨b, x⟩
  cases b
  · rfl
  · have hx : assignment.symm x = x := (Equiv.symm_apply_eq assignment).mpr (hFix x (hPhaseZero rfl)).symm
    simp [wholePeriodPhaseZeroRename, hx]

/-- Fixing the phase-zero endpoints of a piece fixes the entire ordered edge. -/
theorem relinkedWholePeriodEdge_eq_of_endpoints_outside (σ incoming outgoing : Equiv.Perm ι)
    {active : Set ι} (hIn : ∀ x ∉ active, incoming x = x) (hOut : ∀ x ∉ active, outgoing x = x)
    (p : Bool × ι) (hSource : p.1 = true → p.2 ∉ active)
    (hTarget : (originalWholePeriodEdge σ p).2.1 = true → (originalWholePeriodEdge σ p).2.2 ∉ active) :
    relinkedWholePeriodEdge σ incoming outgoing p = originalWholePeriodEdge σ p :=
  Prod.ext (wholePeriodPhaseZeroRename_eq_self outgoing hOut hSource)
    (wholePeriodPhaseZeroRename_eq_self incoming hIn hTarget)

/-- Lifting an assignment on selected marked names fixes all other phase-zero labels. -/
def wholePeriodLiftAssignment (mark : ι → Bool) (selected : Set {x // mark x = true})
    [DecidablePred (· ∈ selected)] (assignment : Equiv.Perm selected) : Equiv.Perm ι :=
  Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype assignment)

/-- Selected marked names, viewed as labels in the original permutation. -/
def wholePeriodSelectedNames (mark : ι → Bool) (selected : Set {x // mark x = true}) : Set ι :=
  Subtype.val '' selected

theorem wholePeriodLiftAssignment_apply_of_notMem (mark : ι → Bool)
    (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (assignment : Equiv.Perm selected) {x : ι} (hx : x ∉ wholePeriodSelectedNames mark selected) :
    wholePeriodLiftAssignment mark selected assignment x = x := by
  by_cases hMark : mark x = true
  · have hNotSelected : (⟨x, hMark⟩ : {x // mark x = true}) ∉ selected := by
      intro hs
      exact hx ⟨_, hs, rfl⟩
    rw [wholePeriodLiftAssignment, Equiv.Perm.ofSubtype_apply_of_mem
      (Equiv.Perm.ofSubtype assignment) hMark, Equiv.Perm.ofSubtype_apply_of_not_mem assignment hNotSelected]
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem (Equiv.Perm.ofSubtype assignment) hMark

theorem wholePeriodLiftAssignment_symm (mark : ι → Bool) (selected : Set {x // mark x = true})
    [DecidablePred (· ∈ selected)] (assignment : Equiv.Perm selected) :
    (wholePeriodLiftAssignment mark selected assignment).symm =
      wholePeriodLiftAssignment mark selected assignment.symm := by
  simp only [wholePeriodLiftAssignment, ← Equiv.Perm.inv_def, map_inv]

/-- The relinked two-step graph gives the raw permutation on phase-zero vertices. -/
theorem wholePeriodHalfStep_twice_phaseZero [Fintype ι] (σ : Equiv.Perm ι) (mark : ι → Bool)
    (selected : Set {x // mark x = true}) [DecidablePred (· ∈ selected)]
    (incoming outgoing : Equiv.Perm selected) (x : ι) :
    let step := wholePeriodHalfStep σ (wholePeriodLiftAssignment mark selected incoming)
      (wholePeriodLiftAssignment mark selected outgoing)
    step (step (true, x)) = (true, reassignWholePeriodPerm σ mark selected incoming outgoing x) := by
  simp only [wholePeriodHalfStep, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false,
    reassignWholePeriodPerm, reassignMarkedPerm, wholePeriodLiftAssignment, Equiv.trans_apply,
    ← Equiv.Perm.inv_def, map_inv]

/-- A piece uses the original trajectory on its physical leg throughout its half-period. -/
noncomputable def wholePeriodPhysicalHalfPath {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (p : Bool × ι) (u : ℝ) : X :=
  γ p.2 ((if p.1 then 0 else β / 2) + u)

/-- Read the relinked trajectory from the new source slot, keeping its old path. -/
noncomputable def relinkedWholePeriodHalfPath {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (outgoing : Equiv.Perm ι) (newSource : Bool × ι) : ℝ → X :=
  wholePeriodPhysicalHalfPath γ β ((wholePeriodPhaseZeroRename outgoing).symm newSource)

/-- The entire trajectory record of each half-period is unchanged by endpoint relinking. -/
theorem relinkedWholePeriodHalfPath_eq {X : Type*} (γ : ι → ℝ → X) (β : ℝ)
    (σ incoming outgoing : Equiv.Perm ι) (p : Bool × ι) :
    relinkedWholePeriodHalfPath γ β outgoing (relinkedWholePeriodEdge σ incoming outgoing p).1 =
      wholePeriodPhysicalHalfPath γ β p := by
  simp only [relinkedWholePeriodHalfPath, relinkedWholePeriodEdge, originalWholePeriodEdge,
    Equiv.symm_apply_apply]

end BoseEinstein.MarkedSegment

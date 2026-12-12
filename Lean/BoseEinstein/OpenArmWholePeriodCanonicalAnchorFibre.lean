import BoseEinstein.MarkedSegmentWholePeriodAnchorFibre
import BoseEinstein.OpenArmWholePeriodOpenRootAffinity

/-! Canonical assignment fibres in stable physical whole-period coordinates. -/

namespace BoseEinstein

open Set MarkedSegment
open scoped Classical

open private eligibleFreeNamesEquiv wholePeriodLiftAssignment_eligibleFreeNames
  from BoseEinstein.MarkedSegmentWholePeriodRootEligibility

noncomputable section

namespace MarkedSegment

private theorem eligible_mul_of_fixedOutside {I : Type*} [Fintype I]
    (σ ρ : Equiv.Perm I) (mark : I → Bool) (P : ℕ) (S : Finset I)
    (hS : ∀ i ∈ S, Eligible σ P mark i) (hFix : ∀ i ∉ S, ρ i = i) (j : I) :
    Eligible (ρ * σ) P mark j ↔ Eligible σ P mark j := by
  let D := Finset.univ \ S
  have hD (i : I) : i ∈ D ↔ i ∉ S := by simp [D]
  have hMark (i : I) (hi : i ∉ D) : mark i = true := (hS i (by simpa only [hD, not_not] using hi)).1
  have hRange : ρ ∈ (Equiv.Perm.ofSubtype : Equiv.Perm {i : I // i ∉ D} →* Equiv.Perm I).range := by
    rw [Equiv.Perm.mem_range_ofSubtype_iff]
    intro i hi hNot
    exact (Equiv.Perm.mem_support.mp hi) (hFix i ((hD i).mp hNot))
  obtain ⟨p, hp⟩ := hRange
  let A : Set {i : I // mark i = true} := {i | i.val ∉ D}
  let e := eligibleFreeNamesEquiv D mark hMark
  let q := e.permCongr p
  have hQ : wholePeriodLiftAssignment mark A q = ρ := (wholePeriodLiftAssignment_eligibleFreeNames D mark hMark p).trans hp
  have hA (i : {i : I // mark i = true}) (hi : i ∈ A) : Eligible σ P mark i.val :=
    hS i.val (by simpa only [hD, not_not] using (show i.val ∉ D from hi))
  have h := eligible_reassignWholePeriodPerm_iff σ mark A q.symm (Equiv.refl _) hA j
  have hEq := reassignWholePeriodPerm_eq_twoCut (Equiv.refl I) σ mark A q.symm (Equiv.refl _)
  change reassignWholePeriodPerm σ mark A q.symm (Equiv.refl _) = _ at hEq
  have hR : wholePeriodLiftAssignment mark A (Equiv.refl _) = 1 := by
    change Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype (1 : Equiv.Perm A)) = 1
    rw [map_one, map_one]
  simp only [Equiv.symm_symm, hQ, Equiv.refl_symm, hR, one_mul] at hEq
  change reassignWholePeriodPerm σ mark A q.symm (Equiv.refl _) = ρ * σ at hEq
  exact hEq ▸ h

end MarkedSegment

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles))
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

/-- The new outgoing-side index of the same original phase-zero mark. -/
def fibreOutgoingLegPerm : Equiv.Perm (Fin b.particles) := a.val.symm * s.first

/-- The new incoming-side assignment expressed in the old phase-zero
indices, independently of the new outgoing assignment. -/
def fibreIncomingLegPerm : Equiv.Perm (Fin b.particles) := s.first.symm * c.val * s.second.symm * s.first

/-- In leg coordinates the change of the closing permutation acts only
at the incoming endpoints of the relinked arms. -/
def fibreClosingRelink : Equiv.Perm (Fin b.particles) := s.fibreOutgoingLegPerm D a * s.fibreIncomingLegPerm D c

theorem fibreClosingRelink_mul_closure : s.fibreClosingRelink D a c * s.closure = a.val.symm * c.val := by
  change (a.val⁻¹ * s.first) * (s.first⁻¹ * c.val * s.second⁻¹ * s.first) * (s.first⁻¹ * s.second) = a.val⁻¹ * c.val
  group

theorem fibreOutgoingLegPerm_eq_of_recorded (i : Fin b.particles) (hi : s.first i ∈ D) :
    s.fibreOutgoingLegPerm D a i = i := by
  change a.val.symm (s.first i) = i
  rw [a.property _ hi, Equiv.symm_apply_apply]

theorem fibreIncomingLegPerm_eq_of_recorded (i : Fin b.particles) (hi : s.first i ∈ D) :
    s.fibreIncomingLegPerm D c i = i := by
  change s.first.symm (c.val (s.second.symm (s.first i))) = i
  rw [← c.property _ hi, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)

include hFree in
theorem fibreClosingRelink_eq_of_inactive (i : Fin b.particles) (hi : i ∉ s.active) :
    s.fibreClosingRelink D a c i = i := by
  have hD : s.first i ∈ D := by
    by_contra hn
    exact hi (by simpa only [Equiv.symm_apply_apply] using hFree (s.first i) hn)
  change s.fibreOutgoingLegPerm D a (s.fibreIncomingLegPerm D c i) = i
  rw [s.fibreIncomingLegPerm_eq_of_recorded D c i hD, s.fibreOutgoingLegPerm_eq_of_recorded D a i hD]

/-- The actual pair of crossed assignments with the same active and
physical time data. The original eligibility test continues to hold. -/
def canonicalFibreStitch : OpenArmWholePeriodStitch b k where
  first := a.val
  second := c.val
  mark := s.mark
  active := s.active
  eligible := by
    intro i hi
    rw [← s.fibreClosingRelink_mul_closure D a c]
    exact (MarkedSegment.eligible_mul_of_fixedOutside s.closure (s.fibreClosingRelink D a c) s.mark
      (halfPieces k) s.active s.eligible (s.fibreClosingRelink_eq_of_inactive D a c hFree) i).mpr (s.eligible i hi)
  halfTime := s.halfTime

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "ρ" => s.fibreClosingRelink D a c

/-- The physical arms keep their anchored slot coordinates in the actual
two-permutation assignment fibre. -/
def canonicalFibrePhysicalArmEquiv : s.Arm ≃ (s').Arm :=
  wholePeriodPhysicalArmRelink ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree)

theorem canonicalFibreStitch_exterior : (s').Exterior = s.Exterior := by
  change wholePeriodExteriorSlots (a.val.symm * c.val) k s.Active = wholePeriodExteriorSlots s.closure k s.Active
  rw [← s.fibreClosingRelink_mul_closure D a c]
  exact wholePeriodExteriorSlots_physicalRelink s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree)

theorem canonicalFibreStitch_exposed : (s').Exposed = s.Exposed := by
  change wholePeriodArmJointComplement (a.val.symm * c.val) k s.Active = wholePeriodArmJointComplement s.closure k s.Active
  rw [← s.fibreClosingRelink_mul_closure D a c]
  exact wholePeriodArmJointComplement_physicalRelink s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree)

theorem canonicalFibreStitch_armSlot (j : s.Arm) (i : Fin (halfPieces k)) :
    wholePeriodChronologicalArmSlot (s').closure k (s').Active (s.canonicalFibrePhysicalArmEquiv D a c hFree j) i =
      wholePeriodChronologicalArmSlot s.closure k s.Active j i := by
  change wholePeriodChronologicalArmSlot (a.val.symm * c.val) k s.Active
    (wholePeriodPhysicalArmRelink ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) j) i = _
  rw [← s.fibreClosingRelink_mul_closure D a c]
  exact wholePeriodChronologicalArmSlot_physicalRelink s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) j i

/-- An anchored outgoing arm is attached to the new name selected by
the outgoing canonical assignment alone. -/
theorem canonicalFibrePhysicalArm_outgoing_name (i : s.Active) :
    (s').first ((s.canonicalFibrePhysicalArmEquiv D a c hFree (i, false)).1.val) = a.val i.val := rfl

/-- An anchored incoming arm is attached to the new name selected by
the incoming canonical assignment alone. -/
theorem canonicalFibrePhysicalArm_incoming_name (i : s.Active) :
    (s').first ((s.canonicalFibrePhysicalArmEquiv D a c hFree (i, true)).1.val) =
      c.val (s.second.symm (s.first i.val)) := by
  change a.val (ρ i.val) = _
  change a.val (a.val.symm (s.first (s.first.symm (c.val (s.second.symm (s.first i.val)))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end OpenArmWholePeriodStitch
end
end BoseEinstein

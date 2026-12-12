import BoseEinstein.OpenArmWholePeriodCanonicalFibreAffinity

/-! Exact phase-zero exclusion masks across the whole-period assignment fibre. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "eV₀" => s.canonicalFibreRootRemovedExposedEquiv D a c hFree t.root
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen

private theorem openRootPhysicalFreezeEnds_nonroot_read (x y : Torus b.side) (z : Z)
    (i : s.Active) (hi : i ≠ t.root) (d : Fin 2) :
    s.openRootPhysicalFreezeEnds t.root x y z.1 i d =
      z.1.1 ⟨s.rootExposedVertex i, fun h ↦ hi (rootExposedVertex_injective s h)⟩ := by
  have h' : (s.freezeArmIndex (i, d)).1 ≠ t.root := hi
  simp only [openRootPhysicalFreezeEnds, ite_eq_right hi, physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior,
    insertOpenRootExterior, splitRootLiftedExterior_symm_apply, s.freezePins_insertRootExposed, dite_eq_right h']
  rfl

set_option maxHeartbeats 1000000 in
/-- The two actual split endpoints are transported by the stable names of
the root and bath marks, with arbitrary independent root positions. -/
theorem canonicalFibreOpenRootPhysicalFreezeEnds_eq (x y : Torus b.side) (z : Z) (i : s.Active) (d : Fin 2) :
    (s').openRootPhysicalFreezeEnds (t').root x y (L z).1 (eI i) d =
      s.openRootPhysicalFreezeEnds t.root x y z.1 i d := by
  by_cases hi : i = t.root
  · subst i
    change (s').openRootPhysicalFreezeEnds (eI t.root) x y (L z).1 (eI t.root) d = _
    simp only [openRootPhysicalFreezeEnds, ite_true]
  · have hi' : eI i ≠ (t').root := fun h ↦ hi ((eI).injective h)
    rw [(s').openRootPhysicalFreezeEnds_nonroot_read (t') x y (L z) (eI i) hi' d,
      s.openRootPhysicalFreezeEnds_nonroot_read t x y z i hi d]
    let p : s.RootRemovedExposed t.root := ⟨s.rootExposedVertex i, fun h ↦ hi (rootExposedVertex_injective s h)⟩
    have h : eV₀ p = ⟨(s').rootExposedVertex (eI i), fun h ↦ hi' (rootExposedVertex_injective (s') h)⟩ := rfl
    change (MeasurableEquiv.piCongrLeft (fun _ : (s').RootRemovedExposed (eI t.root) ↦ Torus b.side) eV₀ z.1.1) _ = _
    erw [← h]
    simp [p, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- After passing to the common original-name coordinates, the true
root clearance agrees on every assignment fibre. -/
theorem canonicalFibreOpenRootEndpointClearance_iff (clearance : ℝ) (z : Z) (x : Torus b.side) :
    (s').openRootEndpointClearance (t') clearance (L z) x ↔ s.openRootEndpointClearance t clearance z x := by
  constructor
  · intro h i hi d
    have h' := h (eI i) (fun hEq ↦ hi ((eI).injective hEq)) d
    rwa [s.canonicalFibreOpenRootPhysicalFreezeEnds_eq D t hFree hFrozen hSelected a c 0 0 z i d] at h'
  · intro h j hj d
    obtain ⟨i, rfl⟩ := (eI).surjective j
    have hi : i ≠ t.root := fun hEq ↦ hj (congrArg eI hEq)
    rw [s.canonicalFibreOpenRootPhysicalFreezeEnds_eq D t hFree hFrozen hSelected a c 0 0 z i d]
    exact h i hi d

private theorem canonicalFibreMarkEquiv_mem_frozen_iff (i : s.Active) : eI i ∈ (t').frozen ↔ i ∈ t.frozen := by
  change eI i ∈ t.frozen ↔ i ∈ t.frozen
  constructor
  · intro h
    have hi : eI (eI i) = eI i := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ (hFrozen _ h))
    exact ((eI).injective hi) ▸ h
  · intro h
    have hi : eI i = i := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ (hFrozen _ h))
    exact hi.symm ▸ h

/-- The phase-zero exclusions between distinct nonroot labels are also
independent of the assignment, including the frozen names. -/
theorem canonicalFibreOpenRootBathSeparated_iff (clearance : ℝ) (z : Z) :
    (s').openRootBathSeparated (t') clearance (L z) ↔ s.openRootBathSeparated t clearance z := by
  have hMem (i : s.Active) := s.canonicalFibreMarkEquiv_mem_frozen_iff D t hFree hFrozen hSelected a c i
  have hEnds (i : s.Active) (d : Fin 2) := s.canonicalFibreOpenRootPhysicalFreezeEnds_eq D t hFree hFrozen hSelected a c 0 0 z i d
  constructor
  · intro h i hi hNF j hj hij d e
    have h' := h (eI i) (fun hEq ↦ hi ((eI).injective hEq)) (fun hF ↦ hNF ((hMem i).mp hF))
      (eI j) (fun hEq ↦ hj ((eI).injective hEq)) (fun hEq ↦ hij ((eI).injective hEq)) d e
    rwa [hEnds i d, hEnds j e] at h'
  · intro h i hi hNF j hj hij d e
    obtain ⟨i, rfl⟩ := (eI).surjective i
    obtain ⟨j, rfl⟩ := (eI).surjective j
    rw [hEnds i d, hEnds j e]
    exact h i (fun hEq ↦ hi (congrArg eI hEq)) (fun hF ↦ hNF ((hMem i).mpr hF))
      j (fun hEq ↦ hj (congrArg eI hEq)) (fun hEq ↦ hij (congrArg eI hEq)) d e

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.OpenArmWholePeriodCanonicalFrozenPrior

/-! Exact anchor-to-mark pins of the physical arms in the whole-period assignment fibre. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

open private armStart armEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private canonicalFibreVertexRename_eq_of_nonMark from BoseEinstein.OpenArmWholePeriodCanonicalAnchorPrior
open private wholePeriodPieceSlot_phaseZero_outside_of_ne_center from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private mem_active_relink_iff from BoseEinstein.MarkedSegmentWholePeriodAnchorFibre

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles))
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "ρ" => s.fibreClosingRelink D a c
local notation "out" => s.fibreOutgoingLegPerm D a
local notation "eV" => s.canonicalFibreExposedEquiv D a c hFree
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "V" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV

/-- The old mark position which supplies the new pin of a given physical
arm. The side selects exactly one original canonical assignment. -/
def canonicalFibreAttachedMark (j : s.Arm) : s.Active := (eI).symm (eA j).1

theorem canonicalFibreAttachedMark_incoming (i : s.Active) :
    (s.canonicalFibreAttachedMark D a c hFree (i, true)).val = s.fibreIncomingLegPerm D c i.val := by
  have hName := s.canonicalFibreMarkEquiv_name D a c hFree (s.canonicalFibreAttachedMark D a c hFree (i, true))
  change (s').first ((eI (s.canonicalFibreAttachedMark D a c hFree (i, true))).val) = _ at hName
  rw [show eI (s.canonicalFibreAttachedMark D a c hFree (i, true)) = (eA (i, true)).1 from Equiv.apply_symm_apply eI _] at hName
  rw [s.canonicalFibrePhysicalArm_incoming_name D a c hFree i] at hName
  change _ = s.first.symm (c.val (s.second.symm (s.first i.val)))
  exact (Equiv.symm_apply_eq s.first).mpr hName |>.symm

theorem canonicalFibreAttachedMark_outgoing (i : s.Active) :
    (s.canonicalFibreAttachedMark D a c hFree (i, false)).val = (out).symm i.val := rfl

/-- The physically fixed outer anchor of each arm has the same exposed
coordinate after either assignment is changed. -/
theorem canonicalFibrePhysicalArm_anchor (j : s.Arm) :
    eV (if j.2 then armStart s j else armEnd s j) =
      if (eA j).2 then armStart (s') (eA j) else armEnd (s') (eA j) := by
  rcases j with ⟨i, d⟩
  have hP : 0 < halfPieces k := by unfold halfPieces; omega
  cases d
  · change eV (armEnd s (i, false)) = armEnd (s') (i, false)
    apply Subtype.ext
    change s.canonicalFibreVertexRename D a (wholePeriodPieceSlot s.closure k i.val (halfPieces k + halfPieces k)) =
      wholePeriodPieceSlot (a.val.symm * c.val) k i.val (halfPieces k + halfPieces k)
    rw [← two_mul, ← s.fibreClosingRelink_mul_closure D a c]
    rw [wholePeriodPieceSlot_relinkOutgoing s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) i (by omega) le_rfl]
    exact canonicalFibreVertexRename_eq_of_nonMark s D a hFree _
      (wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ i.property) le_rfl (by omega))
  · let j := (eA (i, true)).1
    change eV (armStart s (i, true)) = armStart (s') (j, true)
    apply Subtype.ext
    change s.canonicalFibreVertexRename D a (wholePeriodPieceSlot s.closure k i.val 0) =
      wholePeriodPieceSlot (a.val.symm * c.val) k (ρ i.val) 0
    rw [← s.fibreClosingRelink_mul_closure D a c,
      wholePeriodPieceSlot_relinkIncoming s.eligible ρ (s.fibreClosingRelink_eq_of_inactive D a c hFree) i hP]
    exact canonicalFibreVertexRename_eq_of_nonMark s D a hFree _
      (wholePeriodPieceSlot_phaseZero_outside_of_ne_center s.eligible (s.eligible _ i.property) (n := 0) (by omega) (by omega))

/-- Each crossed physical arm is pinned at its original physical anchor
and the original phase-zero position assigned to that arm by its side. -/
theorem canonicalFibrePhysicalArm_freezePins (z : s.ExposedArray) (j : s.Arm) :
    (s').freezePins (eA j) (V z) =
      (fun _ ↦ z (if j.2 then armStart s j else armEnd s j),
        fun _ ↦ z (s.rootExposedVertex (s.canonicalFibreAttachedMark D a c hFree j))) := by
  let i := s.canonicalFibreAttachedMark D a c hFree j
  have hAnchor := s.canonicalFibrePhysicalArm_anchor D a c hFree j
  have hMark : eV (s.rootExposedVertex i) = (s').rootExposedVertex (eA j).1 := by
    rw [s.canonicalFibreExposedEquiv_root D a c hFree i]
    exact congrArg ((s').rootExposedVertex) ((eI).apply_symm_apply (eA j).1)
  have hV (p : s.Exposed) : V z (eV p) = z p :=
    by simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [(s').freezePins_eq_exposed, ← hAnchor, ← hMark]
  simp only [hV]
  rfl

/-- The heat-scaled Gaussian reference at a physical anchor sees only
the actual assigned positional pin and the original duration. -/
theorem canonicalFibrePhysicalArm_freeHeat (z : s.ExposedArray) (j : s.Arm) :
    bridgeEndpointKernel ⟨1, b.side⟩ (s').armDuration.val (fun _ ↦ 1) ((s').freezePins (eA j) (V z)) =
      bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
        (fun _ ↦ z (if j.2 then armStart s j else armEnd s j),
          fun _ ↦ z (s.rootExposedVertex (s.canonicalFibreAttachedMark D a c hFree j))) := by
  rw [s.canonicalFibrePhysicalArm_freezePins D a c hFree z j]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch

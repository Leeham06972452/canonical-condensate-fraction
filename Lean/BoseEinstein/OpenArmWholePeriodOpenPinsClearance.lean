import BoseEinstein.OpenArmWholePeriodOpenEdgeDilute

/-! The crossed physical pin gaps supplied by the actual freeze rule. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootPhysicalFreezeEnds_nonroot_read from BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance
open private openRootNormalizedArmKernel_apply openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (x y : Torus b.side)

local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "anchor" => fun (z : Z) (j : R) ↦ s.observedFreezeAnchor F (Prod.fst (Prod.fst (attachFreezeRecord s t.root x F z))) j
local notation "pin" => s.openRootAcceptedPins t x y
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y

theorem openRootAcceptedPins_anchor (z : Z) (j : R) : (pin z j).1 0 = anchor z j := by
  change (s.freezePins (s.freezeArmIndex j.val) ((s.splitRootExposed t.root).symm
    ((if (s.freezeArmIndex j.val).2 then y else x), z.1.1))).1 0 =
      (s.freezePins (s.freezeArmIndex j.val) ((s.splitRootExposed t.root).symm (x, z.1.1))).1 0
  rw [s.freezePins_insertRootExposed, s.freezePins_insertRootExposed]

theorem openRootAcceptedPins_mark (z : Z) (j : R) : (pin z j).2 0 = ends z.1 j.val.1 j.val.2 := by
  unfold openRootAcceptedPins
  rw [s.freezePins_insertRootExposed]
  by_cases hRoot : j.val.1 = t.root
  · have hRoot' : (s.freezeArmIndex j.val).1 = t.root := hRoot
    rw [dite_eq_left hRoot', openRootPhysicalFreezeEnds, ite_eq_left hRoot]
    change (if (s.freezeArmIndex j.val).2 then y else x) = (if j.val.2 = 0 then y else x)
    rcases (show ∀ d : Fin 2, d = 0 ∨ d = 1 by decide) j.val.2 with hSide | hSide
    · have hDir : (s.freezeArmIndex j.val).2 = true := by
        change (!(finTwoEquiv j.val.2)) = true
        rw [hSide]
        rfl
      rw [hDir, hSide]
      rfl
    · have hDir : (s.freezeArmIndex j.val).2 = false := by
        change (!(finTwoEquiv j.val.2)) = false
        rw [hSide]
        rfl
      rw [hDir, hSide]
      rfl
  · have hRoot' : (s.freezeArmIndex j.val).1 ≠ t.root := hRoot
    rw [dite_eq_right hRoot', openRootPhysicalFreezeEnds_nonroot_read s t x y z j.val.1 hRoot j.val.2]
    rfl

variable [Fintype s.Exterior]
variable (v : Interaction) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "normalized" => s.openRootNormalizedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords geom Finset.univ F ends fill

set_option maxHeartbeats 1000000 in
/-- Positivity of the actual tested bridge forces separation of its
anchor from every other original eligible anchor. -/
theorem openRootAcceptedPins_anchor_separated (z : Z) (j l : R) (hjl : j ≠ l) (hNZ : tested j z univ ≠ 0) :
    clearance < torusDistance b.side ((pin z j).1 0) ((pin z l).1 0) := by
  let p := (s.splitRootExposed t.root).symm ((if (s.freezeArmIndex j.val).2 then y else x), z.1.1)
  let g := (geom).recordedContext z.1 F (ends z.1) fill z.2
  let cut := s.physicalFreezeAnchor (s.freezeArmIndex l.val)
  have hTag : ∀ᵐ a ∂s.openRootFreezeArmKernel t.root x y j.val z.1, a.1 = s.freezeArmIndex j.val :=
    (s.freezeArmKernel_pins_ae j.val (p, fun _ ↦ 0)).mono (fun _ h ↦ h.1)
  have hTag' : ∀ᵐ a ∂tested j z, a.1 = s.freezeArmIndex j.val :=
    (Measure.absolutelyContinuous_of_le (s.openRootTestedArmKernel_le t v x y r u clearance cap visitors fill z j)).ae_le hTag
  have hTag'' : ∀ᵐ a ∂normalized j z, a.1 = s.freezeArmIndex j.val := by
    erw [openRootNormalizedArmKernel_apply s t x y r u clearance cap visitors fill v z j, ite_eq_right hNZ]
    exact Measure.ae_smul_measure hTag' _
  obtain ⟨a, ⟨ha, hAnchor⟩, haTag⟩ := ((s.openRootNormalizedArm_allowed_ae t v x y r u clearance cap visitors fill z j hNZ).and hTag'').exists
  have hPass : ¬ g.initialArmBad (a, ends z.1 j.val.1 j.val.2) := (ha (Finset.mem_univ _)).1
  have hDistinct : s.physicalFreezeAnchor a.1 ≠ cut := by
    rw [haTag]
    exact fun h ↦ hjl (Subtype.ext (s.freezeArmIndex.injective (s.physicalFreezeAnchor_injective h)))
  have hSamePhase : s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a.1) = s.physicalFreezeVertexPhase cut := by
    rw [s.physicalFreezeAnchor_phase, s.physicalFreezeAnchor_phase]
  have hCut : cut ∈ g.originalAnchors := Finset.mem_image.mpr ⟨s.freezeArmIndex l.val, Finset.mem_univ _, rfl⟩
  have hPosition : s.physicalFreezeVertex ((attachFreezeRecord s t.root x F z).1,
      splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)) cut = anchor z l := s.physicalFreezeVertex_anchor _ _
  rw [s.openRootAcceptedPins_anchor, s.openRootAcceptedPins_anchor]
  apply lt_of_not_ge
  intro hBad
  apply hPass
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cut, hCut, ⟨hDistinct, hSamePhase⟩, ?_⟩)))
  change torusDistance b.side (openArmPhysicalAnchor b.side a)
    (s.physicalFreezeVertex ((attachFreezeRecord s t.root x F z).1, splitArmRecord F (ends z.1) z.2 (fun _ ↦ fill)) cut) ≤ clearance
  rw [hAnchor, hPosition]
  exact hBad

/-- True mark pins of different surviving labels are separated on each
valid crossed record, including a split endpoint against the bath. -/
theorem openRootAcceptedPins_mark_separated (z : Z) (j l : R) (hjl : j.val.1 ≠ l.val.1) (hValid : z ∈ valid) :
    clearance < torusDistance b.side ((pin z j).2 0) ((pin z l).2 0) := by
  have h := (s.openRootValidRecords_iff t x y r u clearance cap visitors fill z).mp hValid
  have hSep := (s.openRootEndsSeparated_iff t x y r u clearance cap visitors fill z).mpr ⟨h.1.2, h.2⟩
  rw [s.openRootAcceptedPins_mark, s.openRootAcceptedPins_mark]
  have hNot := hSep j.val.1 (Finset.mem_univ _) j.property l.val.1 (Finset.mem_univ _) hjl.symm j.val.2 l.val.2
  have hEnd : ((openRootRecordedSample s t x y fill z).2 l.val.1 l.val.2).2 = ends z.1 l.val.1 l.val.2 := rfl
  rw [hEnd, ite_self] at hNot
  exact lt_of_not_ge hNot

end
end BoseEinstein.OpenArmWholePeriodStitch

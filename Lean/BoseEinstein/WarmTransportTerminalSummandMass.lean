import BoseEinstein.WarmTransportClosedTerminalLoss

/-! Terminal deletion reads the observed closed terminal event on each physical branch. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private crossedRootAnchor from BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "closed" => s.PhysicalFreezeBranchRecord t.frozen
local notation "split" => s.splitRootFreezeRecord t.frozen t.root

theorem rootRecordAnchor_splitRootFreezeRecord (p : closed) (d : Fin 2) :
    s.rootRecordAnchor t d (split p).1 = s.observedFreezeAnchor t.frozen p.1.1
      ⟨(t.root, d), t.root_unfrozen⟩ := by
  let z := s.splitRootExposed t.root p.1.1
  have hz := (s.splitRootExposed t.root).symm_apply_apply p.1.1
  change s.observedFreezeAnchor t.frozen ((s.splitRootExposed t.root).symm (0, z.2)) _ = _
  rw [← hz]
  change s.observedFreezeAnchor t.frozen ((s.splitRootExposed t.root).symm (0, z.2)) _ =
    s.observedFreezeAnchor t.frozen ((s.splitRootExposed t.root).symm (z.1, z.2)) _
  simp only [observedFreezeAnchor, s.freezePins_insertRootExposed]

theorem physicalFreezeEnds_eq_splitRootFreezeRecord (p : closed) (d : Fin 2) :
    s.physicalFreezeEnds p.1 t.root d = (split p).2 := by
  let z := split p
  have hSplit : insertOpenRootExterior s t.root z.2 z.1.1 = p.1 := by
    exact congrArg Prod.fst ((split).symm_apply_apply p)
  have h := congrFun (congrFun (s.openRootPhysicalFreezeEnds_diag t z.2 z.1.1) t.root) d
  rw [hSplit] at h
  simpa only [openRootPhysicalFreezeEnds, ite_self, ite_true] using h.symm

end OpenArmWholePeriodStitch

variable {b : Box} {T : Temperature} {k : ℕ}
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
variable (j : WholePeriodCanonicalRawBranch b T k) (a : j.Left) (c : j.Right)

local notation "s" => j.stitch
local notation "t" => j.tag
local notation "s'" => j.crossedStitch a c
local notation "t'" => j.crossedTag a c
local notation "F'" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t')
local notation "root'" => OpenArmWholePeriodStitch.FreeRootTag.root (t')
local notation "Closed" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (s') F'
local notation "E" => OpenArmWholePeriodStitch.canonicalFibreRootRemovedFreezeRecordEquiv (s) j.recorded a c
  (OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s) (t)) (OpenArmWholePeriodStitch.FreeRootTag.root (t))
  (OpenArmWholePeriodStitch.FreeRootTag.frozen (t))
local notation "split" => OpenArmWholePeriodStitch.splitRootFreezeRecord (s') F' root'
local notation "relink" => wholePeriodCanonicalSplitTerminalRecord j a c
local notation "terminal" => fun home U ↦ OpenArmWholePeriodStitch.warmTransportClosedTerminalEvent (s') F' r
  home U (Subtype.mk root' (OpenArmWholePeriodStitch.FreeRootTag.root_unfrozen (t')))
local notation "keep" => wholePeriodCanonicalRetainedRootSet b T k r j a c
local notation "law" => OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw (s') F' v r reg clearance cap
  visitors (OpenArmWholePeriodStitch.canonicalFreezeFill (s) (OpenArmWholePeriodStitch.FreeRootTag.root (t)))
local notation "selection" => OpenArmWholePeriodStitch.FreeRootTag.selection (t')

set_option maxHeartbeats 1100000 in
private theorem wholePeriodCanonicalTerminalDeletionSummand_event (home U : Set (Torus b.side)) :
    {p : Closed | (relink p).1 ∈ keep home ∧ (relink p).2 ∈ U} = terminal home U := by
  ext p
  let anchor (d : Fin 2) := (s').observedFreezeAnchor F' p.1.1 ⟨(root', d), (t').root_unfrozen⟩
  have hRelink : relink p = ((E).symm (split p).1, (split p).2) := rfl
  have hA (d : Fin 2) : crossedRootAnchor b T k j a c d ((relink p).1) = anchor d := by
    rw [hRelink]
    change (s').rootRecordAnchor (t') d (E ((E).symm (split p).1)) = _
    exact (congrArg ((s').rootRecordAnchor (t') d) ((E).apply_symm_apply (split p).1)).trans
      ((s').rootRecordAnchor_splitRootFreezeRecord (t') p d)
  have hx : (relink p).2 = (s').physicalFreezeEnds p.1 root' 0 :=
    ((s').physicalFreezeEnds_eq_splitRootFreezeRecord (t') p 0).symm
  change ((crossedRootAnchor b T k j a c 0 (relink p).1 ∈ home ∧
    torusDistance b.side (crossedRootAnchor b T k j a c 0 (relink p).1)
      (crossedRootAnchor b T k j a c 1 (relink p).1) ≤ r) ∧ (relink p).2 ∈ U) ↔
    (s').physicalFreezeEnds p.1 root' 0 ∈ U ∧ anchor 0 ∈ home ∧ torusDistance b.side (anchor 0) (anchor 1) ≤ r
  rw [hA 0, hA 1, hx]
  exact and_comm

set_option maxHeartbeats 1000000 in
/-- The mass of one deletion summand is the exact selected physical
record probability of its terminal event before erasing its name. -/
theorem wholePeriodCanonicalTerminalDeletionSummand_univ_eq_closed (q : ℝ)
    (home U : Set (Torus b.side)) :
    wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors j a c q home U univ =
      law q selection (terminal home U) := by
  rw [wholePeriodCanonicalTerminalDeletionSummand,
    Measure.map_apply (measurable_fst.comp (relink).measurable) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ,
    wholePeriodCanonicalTerminalSelectedRecord_eq_closed,
    wholePeriodCanonicalTerminalDeletionSummand_event r j a c home U]

end
end BoseEinstein

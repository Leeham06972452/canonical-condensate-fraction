import BoseEinstein.WarmTransportGraphEditSelection
import BoseEinstein.OpenArmWholePeriodOpenRootValidity

/-! Editing only free positions leaves the original freeze history unchanged. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private recordedArm_warmSeamEditRecord warmSeam_initialArmBad_iff warmSeam_laterArmBad_iff
  from BoseEinstein.WarmTransportGraphEditSelection

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (x : G → Torus b.side) (hRoot : t.root ∉ G)
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) [Fintype s.Exterior]

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "L" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "rec" => fun z : Z ↦ openRootRecordedSample s t 0 0 fill z

set_option maxHeartbeats 850000 in
include hRoot in
private theorem warm_edit_frozenAt_eq (hFrozen : Disjoint G F) (z : Z) (n : ℕ) :
    let p := rec (s.warmTransportEditRemainder t G x z)
    let p' := rec z
    ((L).context p).rules.frozenAt F p.2 n = ((L).context p').rules.frozenAt F p'.2 n := by
  intro p p'
  let C := (L).context p
  let C' := (L).context p'
  have hRec (i : s.Active) (hi : i ∈ F) : p.2 i = p'.2 i := by
    have hOff : i ∉ G := fun h ↦ Finset.disjoint_left.mp hFrozen h hi
    funext d
    apply Prod.ext
    · exact recordedArm_warmSeamEditRecord s t G x 0 0 fill z i d
    · exact s.openRootPhysicalFreezeEnds_warmTransportEditRemainder_of_notMem t G x hRoot 0 0 z i hOff d
  change C.rules.frozenAt F p.2 n = C'.rules.frozenAt F p'.2 n
  induction n with
  | zero =>
    ext i
    change i ∈ C.rules.initial F p.2 ↔ i ∈ C'.rules.initial F p'.2
    rw [OpenArmFreezeRules.mem_initial, OpenArmFreezeRules.mem_initial]
    apply and_congr_right
    intro hi
    apply or_congr
    · change (∃ d, C.initialArmBad (p.2 i d)) ↔ (∃ d, C'.initialArmBad (p'.2 i d))
      rw [hRec i hi]
      exact exists_congr fun d ↦ warmSeam_initialArmBad_iff s t G x hRoot 0 0 r reg clearance cap visitors fill z (p'.2 i d)
    · apply exists_congr
      intro j
      apply and_congr_right
      intro hj
      rw [hRec i hi, hRec j hj]
      rfl
  | succ n ih =>
    let H := C.rules.frozenAt F p.2 n
    have hSub : H ⊆ F := C.rules.frozenAt_subset F p.2 n
    have hDisj : Disjoint G H := Finset.disjoint_of_subset_right hSub hFrozen
    ext i
    change i ∈ C.rules.step F p.2 H ↔ i ∈ C'.rules.step F p'.2 (C'.rules.frozenAt F p'.2 n)
    rw [← ih, OpenArmFreezeRules.mem_step, OpenArmFreezeRules.mem_step]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro hi
    change (∃ d, C.laterArmBad (openArmFrozenPieceIds (L).layout H p.2)
      (openArmFrozenVertexIds (L).layout H p.2) i d (p.2 i d)) ↔
      (∃ d, C'.laterArmBad (openArmFrozenPieceIds (L).layout H p'.2)
        (openArmFrozenVertexIds (L).layout H p'.2) i d (p'.2 i d))
    rw [hRec i hi]
    exact exists_congr fun d ↦ warmSeam_laterArmBad_iff s t G x hRoot 0 0 r reg clearance cap visitors fill z H
      hDisj i d (p'.2 i d)

include hRoot in
/-- The frozen-history test depends on the frozen pieces and their
recorded positions, which remain fixed during a free-position edit. -/
theorem openRootFrozenHistoryValid_warmTransportEditRemainder (hFrozen : Disjoint G F) (z : Z) :
    s.openRootFrozenHistoryValid t r reg clearance cap visitors fill (s.warmTransportEditRemainder t G x z) ↔
      s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z := by
  unfold openRootFrozenHistoryValid OpenArmFreezeRules.final
  rw [warm_edit_frozenAt_eq s t G x hRoot r reg clearance cap visitors fill hFrozen z]

end
end BoseEinstein.OpenArmWholePeriodStitch

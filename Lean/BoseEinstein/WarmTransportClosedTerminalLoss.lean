import BoseEinstein.WarmTransportCanonicalClosedMass
import BoseEinstein.WarmTransportClosedSelectionLoss

/-! The selection loss counts the actual unfrozen whole-period terminal marks. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)

local notation "X" => Torus b.side
local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "L" => {i : s.Active // i ∉ F}
local notation "arm" => (fun (i : L) (d : Fin 2) ↦ (Subtype.mk (Subtype.val i, d) (Subtype.property i) : R))

/-- A candidate terminal mark is an unfrozen phase-zero vertex in the
terminal set with its incoming anchor at home and with the prescribed
separation of the two anchors. -/
def warmTransportClosedTerminalEvent (r : ℝ) (home U : Set X) (i : L) : Set Z :=
  {z | s.physicalFreezeEnds z.1 i.val 0 ∈ U ∧
    s.observedFreezeAnchor F z.1.1 (arm i 0) ∈ home ∧
    torusDistance b.side (s.observedFreezeAnchor F z.1.1 (arm i 0))
      (s.observedFreezeAnchor F z.1.1 (arm i 1)) ≤ r}

theorem measurableSet_warmTransportClosedTerminalEvent (r : ℝ) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (i : L) :
    MeasurableSet (s.warmTransportClosedTerminalEvent F r home U i) := by
  have hEnd := (measurable_pi_apply (0 : Fin 2)).comp
    ((measurable_pi_apply i.val).comp (s.measurable_physicalFreezeEnds.comp (measurable_fst :
      Measurable (Prod.fst : Z → s.LiftedExterior))))
  have hA (d : Fin 2) : Measurable (fun z : Z ↦ s.observedFreezeAnchor F z.1.1 (arm i d)) :=
    (s.measurable_observedFreezeAnchor F (arm i d)).comp measurable_fst.fst
  exact (hEnd hU).inter ((hA 0 hHome).inter (measurableSet_le
    ((continuous_torusDistance b.side).measurable.comp ((hA 0).prodMk (hA 1))) measurable_const))

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "prior" => Measure.map Prod.fst (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill)
local notation "ν" => s.warmTransportClosedSelectionReference F
local notation "hit" => s.warmTransportClosedTerminalEvent F r

set_option maxHeartbeats 1000000 in
/-- Among actual whole-period terminal marks, selecting either of the two
arms removes at most a `6 * q` fraction of their total expected count. -/
theorem sum_warmTransportClosedTerminalSelectionLoss_le
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z) :
    (∑ sel : R → Bool, ∑ i : L, if sel (arm i 0) = true ∨ sel (arm i 1) = true then
      law q sel (hit home U i) else 0) ≤ ENNReal.ofReal (6 * q) * ∑ i : L, prior (hit home U i) := by
  exact s.sum_warmTransportPhysicalClosedRecordLaw_terminalSelectionLoss_le F v r reg clearance cap visitors fill
    Finset.univ (fun i ↦ arm i 0) (fun i ↦ arm i 1) (hit home U)
    (fun i _ ↦ s.measurableSet_warmTransportClosedTerminalEvent F r home U hHome hU i)
    hRange hr hε hq hq₁ hScale hSmall hMean

end
end BoseEinstein.OpenArmWholePeriodStitch

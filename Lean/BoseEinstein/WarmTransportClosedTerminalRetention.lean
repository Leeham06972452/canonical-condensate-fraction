import BoseEinstein.WarmTransportClosedTerminalLoss

/-! Retained and discarded terminal counts partition the actual closed terminal count. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "R" => RemainingArm F
local notation "L" => {i : s.Active // i ∉ F}
local notation "arm" => (fun (i : L) (d : Fin 2) ↦ (Subtype.mk (Subtype.val i, d) (Subtype.property i) : R))
local notation "lost" => (fun (sel : R → Bool) (i : L) ↦ sel (arm i 0) = true ∨ sel (arm i 1) = true)
local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "prior" => Measure.map Prod.fst (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill)
local notation "ν" => s.warmTransportClosedSelectionReference F
local notation "hit" => s.warmTransportClosedTerminalEvent F r

/-- Expected terminal count before auxiliary arm selection. -/
def warmTransportClosedCandidateTerminalMass (home U : Set X) : ℝ≥0∞ :=
  ∑ i : L, prior (hit home U i)

/-- Expected terminal count after auxiliary arm selection. -/
def warmTransportClosedRetainedTerminalMass (q : ℝ) (home U : Set X) : ℝ≥0∞ :=
  ∑ sel : R → Bool, ∑ i : L, if lost sel i then 0 else law q sel (hit home U i)

set_option maxHeartbeats 1150000 in
/-- The expected retained count plus the expected selection loss equals the
expected candidate count under the original physical record marginal. -/
theorem warmTransportClosedRetainedTerminalMass_add_loss
    (home U : Set X)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z) :
    s.warmTransportClosedRetainedTerminalMass F v r reg clearance cap visitors fill q home U +
      (∑ sel : R → Bool, ∑ i : L, if lost sel i then law q sel (hit home U i) else 0) =
      s.warmTransportClosedCandidateTerminalMass F v r reg clearance cap visitors fill home U := by
  have hLaw := s.sum_warmTransportPhysicalClosedRecordLaw_eq_marginal F v r reg clearance cap visitors fill
    hRange hr hε hq hq₁ hScale hSmall hMean
  have hCount (i : L) : (∑ sel : R → Bool, law q sel (hit home U i)) = prior (hit home U i) := by
    have h := congrArg (fun μ : Measure (s.PhysicalFreezeBranchRecord F) ↦ μ (hit home U i)) hLaw
    simpa only [Measure.finsetSum_apply] using h
  unfold warmTransportClosedRetainedTerminalMass warmTransportClosedCandidateTerminalMass
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hSplit (sel : R → Bool) (i : L) :
      (if lost sel i then 0 else law q sel (hit home U i)) +
        (if lost sel i then law q sel (hit home U i) else 0) = law q sel (hit home U i) := by
    by_cases h : lost sel i <;> simp only [h, ite_true, ite_false, zero_add, add_zero]
  simp_rw [hSplit]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ hCount i

set_option maxHeartbeats 1050000 in
/-- The terminal population loses at most `6 * q` of the expected candidate
count to the positive expansion's auxiliary selection. -/
theorem warmTransportClosedCandidateTerminalMass_le_retained_add_error
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε z) :
    s.warmTransportClosedCandidateTerminalMass F v r reg clearance cap visitors fill home U ≤
      s.warmTransportClosedRetainedTerminalMass F v r reg clearance cap visitors fill q home U +
        ENNReal.ofReal (6 * q) * s.warmTransportClosedCandidateTerminalMass F v r reg clearance cap visitors fill home U := by
  have hEq := s.warmTransportClosedRetainedTerminalMass_add_loss F v r reg clearance cap visitors fill home U
    hRange hr hε hq hq₁ hScale hSmall hMean
  refine hEq.symm.le.trans (add_le_add_right ?_ _)
  exact s.sum_warmTransportClosedTerminalSelectionLoss_le F v r reg clearance cap visitors fill home U hHome hU
    hRange hr hε hq hq₁ hScale hSmall hMean

end
end BoseEinstein.OpenArmWholePeriodStitch

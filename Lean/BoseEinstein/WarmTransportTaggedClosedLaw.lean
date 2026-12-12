import BoseEinstein.WarmTransportTaggedDeletion
import BoseEinstein.WarmTransportClosedSelection

/-! The tagged terminal deletion starts from one root-independent closed law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

/-- The frozen record with its positive selection, independent of which
retained free label might subsequently be deleted. -/
def warmTransportPhysicalClosedRecordLaw (q : ℝ) (sel : RemainingArm F → Bool) :
    Measure (s.PhysicalFreezeBranchRecord F) :=
  (s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun i : FrozenArm F ↦ s.liftedFreezeArmKernel i.val)).withDensity
    (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel)

end OpenArmWholePeriodStitch

variable {b : Box} {T : Temperature} {k : ℕ}
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
variable (j : WholePeriodCanonicalRawBranch b T k) (a : j.Left) (c : j.Right)

set_option maxHeartbeats 650000 in
/-- The law whose projection gives the normalized warm terminal profile
is the closed selection law of the actual crossed stitch. -/
theorem wholePeriodCanonicalTerminalSelectedRecord_eq_closed (q : ℝ) :
    wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors j a c q =
      (j.crossedStitch a c).warmTransportPhysicalClosedRecordLaw (j.crossedTag a c).frozen v r reg clearance cap
        visitors (j.stitch.canonicalFreezeFill j.tag.root) q (j.crossedTag a c).selection := by
  unfold wholePeriodCanonicalTerminalSelectedRecord OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw
  congr 1
  funext p
  exact (j.crossedStitch a c).openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance
    cap visitors (j.stitch.canonicalFreezeFill j.tag.root) (j.crossedTag a c) p q

end
end BoseEinstein

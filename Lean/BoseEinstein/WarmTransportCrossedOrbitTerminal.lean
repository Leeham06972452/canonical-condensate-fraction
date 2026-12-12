import BoseEinstein.WarmTransportCrossedOrbitAggregate

/-! The actual canonical deleted terminal fibre over the measured crossing orbit. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "σ" => Sigma.fst (Sigma.snd p)
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k
  (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "Z" => OpenArmWholePeriodStitch.OpenRootFreezeRecord (WholePeriodCanonicalRawBranch.stitch p) root F
local notation "rec[" a "," c "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (p.crossedStitch a c) F
local notation "E[" a "," c "]" => wholePeriodCanonicalSplitTerminalRecord p a c
local notation "Free" => CanonicalFreeMarks D
local notation "In" => CanonicalAvailableAnchors D τ
local notation "Out" => CanonicalAvailableAnchors D σ
local notation "base[" cross "]" => p.warmTransportCrossedOrbitRepresentative cross
local notation "named[" cross "," names "]" => p.warmTransportCrossedOrbitNamed cross names
local notation "P[" a "," c "," q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "δ[" a "," c "," q "]" => wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors p a c q

/-- A physical closed record contributes its original tagged remainder
when the root has the prescribed home and terminal position. -/
def warmTransportCrossedTerminalDeletionTest (a : p.Left) (c : p.Right)
    (home U : Set X) (test : Z → ℝ≥0∞) (z : rec[a,c]) : ℝ≥0∞ :=
  {z' | (E[a,c] z').1 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧
    (E[a,c] z').2 ∈ U}.indicator (test ∘ Prod.fst ∘ E[a,c]) z

theorem measurable_warmTransportCrossedTerminalDeletionTest (a : p.Left) (c : p.Right)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (test : Z → ℝ≥0∞) (hTest : Measurable test) :
    Measurable (p.warmTransportCrossedTerminalDeletionTest r a c home U test) := by
  have hKeep := measurableSet_wholePeriodCanonicalRetainedRootSet b T k r p a c home hHome
  exact (hTest.comp (measurable_fst.comp E[a,c].measurable)).indicator (E[a,c].measurable (hKeep.prod hU))

set_option maxHeartbeats 1250000 in
theorem lintegral_wholePeriodCanonicalTerminalDeletionSummand_crossedRecord (a : p.Left) (c : p.Right)
    (q : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (test : Z → ℝ≥0∞) (hTest : Measurable test) :
    (∫⁻ z, test z ∂δ[a,c,q] home U) =
      ∫⁻ z, p.warmTransportCrossedTerminalDeletionTest r a c home U test z ∂P[a,c,q] := by
  have hKeep := measurableSet_wholePeriodCanonicalRetainedRootSet b T k r p a c home hHome
  have hHit : MeasurableSet {z' : rec[a,c] | (E[a,c] z').1 ∈
      wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧ (E[a,c] z').2 ∈ U} :=
    (E[a,c]).measurable (hKeep.prod hU)
  unfold wholePeriodCanonicalTerminalDeletionSummand
  erw [lintegral_map hTest (measurable_fst.comp (E[a,c]).measurable), ← lintegral_indicator hHit]
  rfl

set_option maxHeartbeats 1600000 in
/-- The original raw canonical terminal deletion is an exact measured sum
over physical crossings and original terminal-name assignments. -/
theorem lintegral_wholePeriodCanonicalTerminalDeletionSummand_crossedOrbits
    (q : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (test : Z → ℝ≥0∞) (hTest : Measurable test) :
    (∑ a : p.Left, ∑ c : p.Right, ∫⁻ z, test z ∂δ[a,c,q] home U) =
    ∑ cross : In ≃ Out, ∫⁻ z, (∑ names : Free ≃ In,
      p.warmTransportCrossedTerminalDeletionTest r (named[cross,names]).1 (named[cross,names]).2 home U test
        (p.warmTransportCrossedOrbitRead cross names z))
      ∂P[(base[cross]).1,(base[cross]).2,q] := by
  simp_rw [p.lintegral_wholePeriodCanonicalTerminalDeletionSummand_crossedRecord v r reg clearance cap visitors
    _ _ q home U hHome hU test hTest]
  exact p.lintegral_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbits v r reg clearance cap visitors q
    (fun a c ↦ p.warmTransportCrossedTerminalDeletionTest r a c home U test)
    (fun a c ↦ p.measurable_warmTransportCrossedTerminalDeletionTest r a c home U hHome hU test hTest)

end
end BoseEinstein.WholePeriodCanonicalRawBranch

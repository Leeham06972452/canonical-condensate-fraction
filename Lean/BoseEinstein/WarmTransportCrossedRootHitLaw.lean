import BoseEinstein.WarmTransportCrossedPhysicalTerminalEvent
import BoseEinstein.WarmTransportTerminalHitDisintegration

/-! The conditional hit density at each actual physical label of a
crossed selected whole-period record. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 175000

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a : p.Left) (c : p.Right)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "s" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "t" => WholePeriodCanonicalRawBranch.crossedTag p a c
local notation "fill" => OpenArmWholePeriodStitch.canonicalFreezeFill p.stitch p.tag.root
local notation "aux[" j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p a c j
local notation "Z[" j "]" => (s).OpenRootFreezeRecord (aux[j]).root (aux[j]).frozen
local notation "split[" j "]" => (s).splitRootFreezeRecord (aux[j]).frozen (aux[j]).root
local notation "prior[" j "]" => (s).rootRemovedFreezeRecordMeasure (aux[j]).frozen (aux[j]).root
local notation "P" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c
local notation "section[" j "," q "]" => fun z : Z[j] × X ↦ ((s).openRootPositiveBranchWeight (aux[j]) v
  z.2 z.2 r reg clearance cap visitors fill q (aux[j]).selection z.1).toReal

/-- The selected physical law is unchanged when exposing any retained
free physical label as the auxiliary root. -/
theorem wholePeriodCanonicalTerminalSelectedRecord_eq_auxiliary_closed (j : In) (q : ℝ) :
    P q = (s).warmTransportPhysicalClosedRecordLaw (aux[j]).frozen v r reg clearance cap visitors
      fill q (aux[j]).selection :=
  wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p a c q

set_option maxHeartbeats 1900000 in
/-- Restrict the actual crossed positive law to a terminal hit at one
physical free label and erase it. The resulting measure is the exact
exterior marginal weighted by the home mask and the diagonal
conditional hit probability. -/
theorem map_normalized_wholePeriodCanonicalTerminalSelectedRecord_terminalHit (j : In)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hMass : 0 < P q univ)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    let M := (P q univ)⁻¹ • P q
    let κ := deletionExteriorConditional volume section[j,q]
    let ν := deletionExteriorMeasure prior[j] volume section[j,q]
    ((M.restrict (p.warmTransportCrossedPhysicalTerminalEvent a c j r home U)).map (Prod.fst ∘ split[j])) =
      ν.withDensity (((s).warmTransportRootHomeAllowed (aux[j]) r home).indicator (fun z ↦ κ z U)) := by
  intro M κ ν
  have hP := p.wholePeriodCanonicalTerminalSelectedRecord_eq_auxiliary_closed a c v r reg clearance cap visitors j q
  have hPos : 0 < (s).warmTransportPhysicalClosedRecordLaw (aux[j]).frozen v r reg clearance cap visitors
      fill q (aux[j]).selection univ :=
    (Iff.of_eq (congrArg (fun m : Measure ((s).PhysicalFreezeBranchRecord (aux[j]).frozen) ↦ 0 < m univ) hP)).mp hMass
  have h := (s).map_normalized_warmTransportPhysicalClosedRecordLaw_terminalHit (aux[j]) v r reg clearance cap visitors
    fill hq hq₁ hPos home U hHome hU
  let terminal := p.warmTransportCrossedPhysicalTerminalEvent a c j r home U
  let erase := Prod.fst ∘ split[j]
  exact (congrArg (fun m : Measure ((s).PhysicalFreezeBranchRecord (aux[j]).frozen) ↦
    ((((m univ)⁻¹ • m).restrict terminal).map erase)) hP).trans h

end
end BoseEinstein.WholePeriodCanonicalRawBranch

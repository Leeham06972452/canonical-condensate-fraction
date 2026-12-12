import BoseEinstein.WarmTransportCrossedCanonicalErasedKernel
import BoseEinstein.WarmTransportCrossedRootHitLaw

/-! The actual terminal-label kernel is weighted by its physical
conditional hit on the root-removed marginal. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st[" cross "]" => WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2
local notation "fill" => OpenArmWholePeriodStitch.canonicalFreezeFill p.stitch p.tag.root
local notation "aux[" cross "," j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p
  (base[cross]).1 (base[cross]).2 j
local notation "Z[" cross "," j "]" => (st[cross]).OpenRootFreezeRecord (aux[cross,j]).root (aux[cross,j]).frozen
local notation "prior[" cross "," j "]" => (st[cross]).rootRemovedFreezeRecordMeasure (aux[cross,j]).frozen
  (aux[cross,j]).root
local notation "P[" cross "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p
  (base[cross]).1 (base[cross]).2
local notation "section[" cross "," j "," q "]" => fun z : Z[cross,j] × X ↦
  ((st[cross]).openRootPositiveBranchWeight (aux[cross,j]) v z.2 z.2 r reg clearance cap visitors
    fill q (aux[cross,j]).selection z.1).toReal

/-- Under the exact selected crossed law, the normalized terminal-label
contribution is the original-name kernel on the actual retained
exterior, weighted by its conditional diagonal hit. -/
theorem warmTransportCrossedEndpointNameKernel_normalized_terminalHit
    (cross : In ≃ Out) (j : In) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hMass : 0 < P[cross] q univ)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    let M := (P[cross] q univ)⁻¹ • P[cross] q
    let κ := deletionExteriorConditional volume section[cross,j,q]
    let ν := deletionExteriorMeasure prior[cross,j] volume section[cross,j,q]
    p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ
      M.restrict (p.warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 (base[cross]).2 j r home U) =
      p.warmTransportCrossedErasedNameKernel cross j ∘ₘ
        ν.withDensity (((st[cross]).warmTransportRootHomeAllowed (aux[cross,j]) r home).indicator
          (fun z ↦ κ z U)) := by
  intro M κ ν
  have h := p.map_normalized_wholePeriodCanonicalTerminalSelectedRecord_terminalHit (base[cross]).1 (base[cross]).2
    v r reg clearance cap visitors j hq hq₁ hMass home U hHome hU
  erw [p.warmTransportCrossedEndpointNameKernel_comp_eq_erased cross j, h]
  rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch

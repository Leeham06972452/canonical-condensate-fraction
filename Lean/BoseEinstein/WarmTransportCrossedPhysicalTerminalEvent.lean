import BoseEinstein.WarmTransportCrossedNamedRoot
import BoseEinstein.WarmTransportTerminalSummandMass

/-! The actual retained terminal event is tested at one physical free
seam in the original-name counting fibre. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion
open private wholePeriodCanonicalTerminalDeletionSummand_event from BoseEinstein.WarmTransportTerminalSummandMass
open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

set_option quotPrecheck false

local notation "X" => Torus b.side
local notation "K" => canonicalFreeAssignmentPairNames p.recorded p.1 p.2.1
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k
  (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "s[" a "," c "]" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "rec[" a "," c "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord s[a,c] F
local notation "In" => CanonicalAvailableAnchors p.recorded p.1
local notation "Out" => CanonicalAvailableAnchors p.recorded p.2.1
local notation "Free" => CanonicalFreeMarks p.recorded
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n
local notation "e[" a "," c "]" => wholePeriodCanonicalSplitTerminalRecord p a c

/-- The terminal event at a specified free physical seam. -/
def warmTransportCrossedPhysicalTerminalEvent (a : p.Left) (c : p.Right)
    (j : In) (r : ℝ) (home U : Set X) : Set rec[a,c] :=
  (s[a,c]).warmTransportClosedTerminalEvent F r home U
    ⟨p.warmTransportCrossedFreeMark a c j, p.warmTransportCrossedFreeMark_unfrozen a c j⟩

theorem measurableSet_warmTransportCrossedPhysicalTerminalEvent (a : p.Left) (c : p.Right)
    (j : In) (r : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    MeasurableSet (p.warmTransportCrossedPhysicalTerminalEvent a c j r home U) :=
  (s[a,c]).measurableSet_warmTransportClosedTerminalEvent F r home U hHome hU _

set_option maxHeartbeats 1200000 in
/-- Changing the original names at the fixed physical crossing
preserves the terminal event at each specified physical seam. -/
theorem preimage_warmTransportCrossedPhysicalTerminalEvent (a a' : p.Left) (c c' : p.Right)
    (h : (s[a,c]).closure = (s[a',c']).closure)
    (j : In) (r : ℝ) (home U : Set X) :
    p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F ⁻¹'
      p.warmTransportCrossedPhysicalTerminalEvent a' c' j r home U =
      p.warmTransportCrossedPhysicalTerminalEvent a c j r home U := by
  ext z
  let i := p.warmTransportCrossedFreeMark a c j
  let u (d : Fin 2) : RemainingArm F := ⟨(i, d), p.warmTransportCrossedFreeMark_unfrozen a c j⟩
  let zz := p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F z
  change (s[a',c']).physicalFreezeEnds zz.1 i 0 ∈ U ∧
      (s[a',c']).observedFreezeAnchor F zz.1.1 (u 0) ∈ home ∧
      torusDistance b.side ((s[a',c']).observedFreezeAnchor F zz.1.1 (u 0))
        ((s[a',c']).observedFreezeAnchor F zz.1.1 (u 1)) ≤ r ↔
    (s[a,c]).physicalFreezeEnds z.1 i 0 ∈ U ∧
      (s[a,c]).observedFreezeAnchor F z.1.1 (u 0) ∈ home ∧
      torusDistance b.side ((s[a,c]).observedFreezeAnchor F z.1.1 (u 0))
        ((s[a,c]).observedFreezeAnchor F z.1.1 (u 1)) ≤ r
  erw [p.warmTransportCrossedOrbit_physicalFreezeEnds a a' c c' h z.1 i 0,
    p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z.1 (u 0),
    p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z.1 (u 1)]

set_option maxHeartbeats 1450000 in
/-- In the actual terminal deletion, naming determines which physical
seam is tested. Its clearance and terminal test then depend only on
that seam and the common crossed physical record. -/
theorem warmTransportCrossedNamedTerminalEvent_eq_physical
    (cross : In ≃ Out) (n : Free ≃ In) (r : ℝ) (home U : Set X) :
    let a := (named[cross,n]).1
    let c := (named[cross,n]).2
    p.warmTransportCrossedOrbitRead cross n ⁻¹'
      {z | (e[a,c] z).1 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧
        (e[a,c] z).2 ∈ U} =
      p.warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 (base[cross]).2
        (n p.warmTransportOriginalFreeRoot) r home U := by
  intro a c
  erw [wholePeriodCanonicalTerminalDeletionSummand_event r p a c home U]
  have hName : ((K) (a, c)).2 = n := congrArg Prod.snd ((K).apply_symm_apply (cross, n))
  have hRoot : p.warmTransportCrossedFreeMark a c (n p.warmTransportOriginalFreeRoot) =
      (p.crossedTag a c).root := by
    rw [← hName]
    exact p.warmTransportCrossedFreeMark_root a c
  have hEvent : (s[a,c]).warmTransportClosedTerminalEvent F r home U
      ⟨(p.crossedTag a c).root, (p.crossedTag a c).root_unfrozen⟩ =
      p.warmTransportCrossedPhysicalTerminalEvent a c (n p.warmTransportOriginalFreeRoot) r home U :=
    congrArg ((s[a,c]).warmTransportClosedTerminalEvent F r home U) (Subtype.ext hRoot.symm)
  exact (congrArg (fun U₀ : Set rec[a,c] ↦ p.warmTransportCrossedOrbitRead cross n ⁻¹' U₀) hEvent).trans
    (p.preimage_warmTransportCrossedPhysicalTerminalEvent (base[cross]).1 a (base[cross]).2 c
      (p.crossedStitch_closure_eq_of_pairing _ _ _ _ (warmTransportCrossedOrbit_pairing p cross n))
      (n p.warmTransportOriginalFreeRoot) r home U)

end
end BoseEinstein.WholePeriodCanonicalRawBranch

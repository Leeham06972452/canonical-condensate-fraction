import BoseEinstein.WarmTransportCrossedOrbitCutoff
import BoseEinstein.WarmTransportClosedMeasuredSelection

/-! Reduction of the warm selected crossing orbit to its geometric freeze tests. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)
  (F : Finset (p.stitch).Active) (v : Interaction) (r reg clearance : ℝ)
  (cap visitors : ℕ) (fill : (p.stitch).FreezeArm)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'
local notation "Z" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (s) F
local notation "E[" h "]" => p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F
local notation "G" => OpenArmWholePeriodStitch.physicalFreezeGeometry (s) r reg clearance cap visitors fill
local notation "G'" => OpenArmWholePeriodStitch.physicalFreezeGeometry (s') r reg clearance cap visitors fill
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords G Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s)) fill
local notation "valid'" => OpenArmLocalVertexFreezeGeometry.validRecords G' Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s')) fill
local notation "allow" => OpenArmLocalVertexFreezeGeometry.allowedArms G Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s)) fill
local notation "allow'" => OpenArmLocalVertexFreezeGeometry.allowedArms G' Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s')) fill

set_option maxHeartbeats 1200000 in
/-- Equality of the physical geometric tests suffices for equality of
the exact closed positive selection densities on a fixed crossing. -/
theorem warmTransportCrossedOrbitSelectionWeight_eq_of_tests (h : (s).closure = (s').closure)
    (q : ℝ) (sel : RemainingArm F → Bool) (z : Z)
    (hValid : E[h] z ∈ valid' ↔ z ∈ valid)
    (hAllow : ∀ j, allow' (E[h] z) j = allow z j) :
    (s').warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel (E[h] z) =
      (s).warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel z := by
  have hPins (j : RemainingArm F) :
      (s').liftedFreezeArmKernel j.val (E[h] z).1 = (s).liftedFreezeArmKernel j.val z.1 :=
    p.warmTransportCrossedOrbitLiftedFreezeArmKernel a a' c c' h z.1 j.val
  have hTested (j : RemainingArm F) :
      (s').physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill (E[h] z) j =
        (s).physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill z j := by
    unfold OpenArmWholePeriodStitch.physicalFreezeTestedArmMeasure
    exact congrArg₂ Measure.withDensity
      (congrArg₂ Measure.restrict (hPins j) (hAllow j))
      (funext (p.warmTransportCrossedOrbit_physicalFreezeUnaryDensity a a' c c' h F v j z))
  have hMass (j : RemainingArm F) := congrArg (fun M : Measure (s).FreezeArm ↦ M univ) (hTested j)
  have hNorm (j : RemainingArm F) :
      (s').physicalFreezeNormalizedArm F v r reg clearance cap visitors fill (E[h] z) j =
        (s).physicalFreezeNormalizedArm F v r reg clearance cap visitors fill z j := by
    unfold OpenArmWholePeriodStitch.physicalFreezeNormalizedArm
    erw [hMass j]
    split_ifs
    · exact hPins j
    · exact congrArg (fun μ : Measure (s).FreezeArm ↦ (_)⁻¹ • μ) (hTested j)
  have hProduct :
      (s').physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill (E[h] z) =
        (s).physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill z := by
    unfold OpenArmWholePeriodStitch.physicalFreezeNormalizedProduct
    congr 1
    exact funext hNorm
  have hSel :
      (s').physicalFreezeSelectionWeight F v r reg clearance cap visitors fill (E[h] z) q sel =
        (s).physicalFreezeSelectionWeight F v r reg clearance cap visitors fill z q sel := by
    unfold OpenArmWholePeriodStitch.physicalFreezeSelectionWeight
    have hEdges := p.warmTransportCrossedOrbit_freezeCutoffEdges a a' c c' h F r cap z.1
    have hMom (H : Finset (Sym2 (RemainingArm F))) :
        (∫ u, ∏ e ∈ H, (s').freezeMutualDeficit F v e (fun j ↦ u j.val) ∂
          (s').physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill (E[h] z)) =
        ∫ u, ∏ e ∈ H, (s).freezeMutualDeficit F v e (fun j ↦ u j.val) ∂
          (s).physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill z := by
      erw [hProduct]
      apply integral_congr_ae
      filter_upwards with u
      exact Finset.prod_congr rfl fun e _ ↦ p.warmTransportCrossedOrbit_freezeMutualDeficit a a' c c' h F v z e u
    erw [hEdges, funext hMom]
    congr 1
  have hProd :
      (∏ j : RemainingArm F, (s').physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
        (E[h] z) j univ) =
      ∏ j : RemainingArm F, (s).physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill z j univ :=
    Finset.prod_congr rfl fun j _ ↦ hMass j
  have hRec :
      (valid').indicator ((s').physicalFreezeRecordDensity F v fill) (E[h] z) =
        (valid).indicator ((s).physicalFreezeRecordDensity F v fill) z := by
    by_cases hz : z ∈ valid
    · erw [indicator_of_mem (hValid.mpr hz), indicator_of_mem hz]
      exact p.warmTransportCrossedOrbit_physicalFreezeRecordDensity a a' c c' h F v z fill
    · erw [indicator_of_notMem (fun hx ↦ hz (hValid.mp hx)), indicator_of_notMem hz]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hRec hProd) (congrArg ENNReal.ofReal hSel)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Once the geometric freeze tests agree, the selected measured branch
itself is the same throughout the original-name crossing orbit. -/
theorem map_warmTransportPhysicalClosedRecordLaw_eq_of_orbitTests (h : (s).closure = (s').closure)
    (q : ℝ) (sel : RemainingArm F → Bool)
    (hValid : ∀ z : Z, E[h] z ∈ valid' ↔ z ∈ valid)
    (hAllow : ∀ (z : Z) j, allow' (E[h] z) j = allow z j) :
    ((s).warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q sel).map E[h] =
      (s').warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q sel := by
  let w := (s').warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel
  have hw : Measurable w := (s').measurable_warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel
  have hPull :
      (s).warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel = w ∘ E[h] := by
    funext z
    exact (p.warmTransportCrossedOrbitSelectionWeight_eq_of_tests a a' c c' F v r reg clearance cap visitors fill
      h q sel z (hValid z) (hAllow z)).symm
  have hMap := map_withDensity_comp_of_preserving (p.measurePreserving_warmTransportCrossedOrbitFreezeEquiv a a' c c' h F) hw
  erw [← hPull] at hMap
  exact hMap

end
end BoseEinstein.WholePeriodCanonicalRawBranch

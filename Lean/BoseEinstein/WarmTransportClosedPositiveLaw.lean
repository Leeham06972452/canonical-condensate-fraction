import BoseEinstein.WarmTransportClosedMeasuredSelection
import BoseEinstein.WarmTransportTaggedClosedLaw
import BoseEinstein.DeletionTransportTerminalSelectionCoupling

/-! Summing the closed selections recovers the actual measured physical frozen branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private withDensity_finsetSum from BoseEinstein.DeletionTransportTerminalSelectionCoupling

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "U" => (R → s.FreezeArm)
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "S" => OpenArmLocalVertexFreezeGeometry.validRecords (G) Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeRecordDensity F v fill
local notation "K" => s.physicalFreezeSurvivorKernel F v r reg clearance cap visitors fill
local notation "mutual" => s.physicalFreezeMutualDensity F v
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "normalized" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill
local notation "law" => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "density" => s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill

def warmTransportClosedSelectionReference : Measure Z :=
  s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun i : FrozenArm F ↦ s.liftedFreezeArmKernel i.val)

local notation "ν" => s.warmTransportClosedSelectionReference F

instance : IsFiniteMeasure ν := by unfold warmTransportClosedSelectionReference; infer_instance

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem map_physicalFreezeBranchLaw_fst :
    (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill).map Prod.fst =
      (ν).withDensity (fun p ↦ (S).indicator weight p * ∫⁻ u, mutual (p, u) ∂K p) := by
  let w := (S).indicator weight
  have hS : MeasurableSet S :=
    (G).measurableSet_recordedSectionValid Finset.univ F s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hw : Measurable w := (s.measurable_physicalFreezeRecordDensity F v fill).indicator hS
  have hMu : Measurable mutual := s.measurable_physicalFreezeMutualDensity F v
  have hI : Measurable (fun p : Z ↦ ∫⁻ u, mutual (p, u) ∂K p) := hMu.lintegral_kernel_prod_right'
  have hLaw : s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill =
      (((ν).withDensity w) ⊗ₘ K).withDensity mutual := by
    change (((((ν).restrict S).withDensity weight) ⊗ₘ K).withDensity mutual) = _
    have hDensity : (ν).withDensity w = ((ν).restrict S).withDensity weight := withDensity_indicator hS _
    rw [hDensity]
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let _ : SFinite ((ν).withDensity w) := Measure.withDensity.instSFinite
  rw [hLaw]
  ext T hT
  have hPre : Prod.fst ⁻¹' T = T ×ˢ (univ : Set U) := by ext p; simp
  rw [Measure.map_apply measurable_fst hT, hPre, withDensity_apply _ (hT.prod MeasurableSet.univ),
    Measure.setLIntegral_compProd hMu hT MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hw hI hT, withDensity_apply _ hT]
  rfl

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Summing all auxiliary selections returns the original whole-period
frozen marginal. The retained edge mean is only required where the
physical record and individual tested masses are positive. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_eq_marginal
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ᵐ z ∂ν, z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
        (fun j ↦ u j.val) ∂normalized z) ≤ ε) :
    (∑ sel : R → Bool, law q sel) = (s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill).map Prod.fst := by
  rw [map_physicalFreezeBranchLaw_fst s F v r reg clearance cap visitors fill]
  change (∑ sel : R → Bool, (ν).withDensity (density q sel)) = _
  rw [← withDensity_finsetSum ν _
    (fun sel _ ↦ s.measurable_warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel)]
  apply withDensity_congr_ae
  filter_upwards [hMean] with z hz
  unfold warmTransportClosedSelectionWeight
  rw [← Finset.mul_sum]
  by_cases hValid : z ∈ S
  · rw [indicator_of_mem hValid]
    by_cases hW : weight z = 0
    · rw [hW, zero_mul, zero_mul, zero_mul]
    by_cases hTest : (∏ j : R, tested z j univ) = 0
    · simp only [s.physicalFreezeSurvivorKernel_eq_smul_normalized F v r reg clearance cap visitors fill z, hTest,
        zero_smul, lintegral_zero_measure, mul_zero, mul_zero, zero_mul]
    · rw [(s.physicalFreezePositiveExpansion F v r reg clearance cap visitors fill hRange hr z
        hε hq hq₁ hScale hSmall (hz hValid hW hTest)).1, mul_assoc]
  · rw [indicator_of_notMem hValid, zero_mul, zero_mul, zero_mul]

end
end BoseEinstein.OpenArmWholePeriodStitch

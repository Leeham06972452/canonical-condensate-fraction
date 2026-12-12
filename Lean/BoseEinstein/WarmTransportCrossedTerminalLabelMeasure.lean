import BoseEinstein.WarmTransportCrossedEndpointLabelLaw
import BoseEinstein.WarmTransportProfileTaggedLaw

/-! Exact physical-label factorization of the warm canonical terminal
measure on each crossed recorded fibre and on the full remainder. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 180000

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Free" => CanonicalFreeMarks D
local notation "Names" => Free ≃ In
local notation "root" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord s F
  (@OpenArmWholePeriodStitch.FreeRootTag.root b k s t)
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n
local notation "crossedRecord[" cross "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord
  (WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2) F
local notation "law[" a "," c "," q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "hit[" cross "," j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedPhysicalTerminalEvent
  p (base[cross]).1 (base[cross]).2 j r

/-- A physical crossing contributes one terminal restriction per free
seam, each followed by its exact conditional original-name kernel. -/
def warmTransportCrossedTerminalLabelMeasure (q : ℝ) (home U : Set X) (cross : In ≃ Out) : Measure Y :=
  ∑ j : In, (Fintype.card {n : Names // n root = j} : ℝ≥0∞) •
    (p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ
      (law[(base[cross]).1,(base[cross]).2,q]).restrict (hit[cross,j] home U))

set_option maxHeartbeats 2100000 in
theorem sum_wholePeriodCanonicalTerminalDeletionSummand_eq_crossedLabelMeasure
    (q : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (∑ a : p.Left, ∑ c : p.Right,
      wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors p a c q home U) =
    ∑ cross : In ≃ Out, p.warmTransportCrossedTerminalLabelMeasure v r reg clearance cap visitors q home U cross := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_finsetSum_measure]
  rw [p.lintegral_wholePeriodCanonicalTerminalDeletionSummand_crossedOrbits
    v r reg clearance cap visitors q home U hHome hU g hg]
  apply Finset.sum_congr rfl
  intro cross _
  let μ := law[(base[cross]).1,(base[cross]).2,q]
  have hLabel := p.sum_warmTransportCrossedTerminalNames_eq_labelLaw cross μ r home U
  change _ = ∫⁻ z, g z ∂p.warmTransportCrossedTerminalLabelMeasure v r reg clearance cap visitors q home U cross
  unfold warmTransportCrossedTerminalLabelMeasure
  erw [← hLabel, lintegral_finsetSum_measure, lintegral_finsetSum (Finset.univ : Finset Names) (fun n _ ↦
    (p.measurable_warmTransportCrossedTerminalDeletionTest r _ _ home U hHome hU g hg).comp
      (p.warmTransportCrossedOrbitRead cross n).measurable)]
  apply Finset.sum_congr rfl
  intro n _
  let G := p.warmTransportCrossedEndpointNameRead cross n
  let A := hit[cross,n root] home U
  have hG := p.measurable_warmTransportCrossedEndpointNameRead cross n
  have hA := p.measurableSet_warmTransportCrossedPhysicalTerminalEvent
    (base[cross]).1 (base[cross]).2 (n root) r home U hHome hU
  erw [lintegral_map hg hG, ← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  let a := (named[cross,n]).1
  let c := (named[cross,n]).2
  let O := p.warmTransportCrossedOrbitRead cross n
  let e := wholePeriodCanonicalSplitTerminalRecord p a c
  let S := {u | (e u).1 ∈ wholePeriodCanonicalRetainedRootSet b T k r p a c home ∧ (e u).2 ∈ U}
  have hEvent : O ⁻¹' S = A := p.warmTransportCrossedNamedTerminalEvent_eq_physical cross n r home U
  change S.indicator (g ∘ Prod.fst ∘ e) (O z) = A.indicator (fun u ↦ g (G u)) z
  by_cases hz : z ∈ A
  · have hz' : O z ∈ S := show z ∈ O ⁻¹' S from hEvent.symm ▸ hz
    erw [indicator_of_mem hz', indicator_of_mem hz]
    rfl
  · have hz' : O z ∉ S := fun h ↦ hz (hEvent ▸ (show z ∈ O ⁻¹' S from h))
    erw [indicator_of_notMem hz', indicator_of_notMem hz]

end WholePeriodCanonicalRawBranch

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

set_option maxHeartbeats 2200000 in
/-- The full canonical terminal law is an exact measured mixture of
physical crossed terminal-label kernels in canonical remainder coordinates. -/
theorem warmTransportTerminalDeletionLaw_eq_crossedLabelMeasure
    (α q ρ : ℝ) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T) •
      ∑ i : Tag, wholePeriodCanonicalMarkWeight b α (rep i).2.2.1 •
        (∑ cross, (rep i).warmTransportCrossedTerminalLabelMeasure v r reg clearance cap visitors
          q home U cross).map (Sigma.mk i) := by
  rw [warmTransportTerminalDeletionLaw_eq_smul_tagged b T k v r reg clearance cap visitors α q home U hHome hU ρ,
    wholePeriodCanonicalTerminalDeletion, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(rep i).sum_wholePeriodCanonicalTerminalDeletionSummand_eq_crossedLabelMeasure
    v r reg clearance cap visitors q home U hHome hU]

end
end BoseEinstein

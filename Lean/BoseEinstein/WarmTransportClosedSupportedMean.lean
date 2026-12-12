import BoseEinstein.WarmTransportClosedPositiveLaw
import BoseEinstein.OpenArmWholePeriodCanonicalBranches

/-! The open supported mean on diagonal sections controls the whole closed record. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private warmClosedNormalizedProductKernel warmClosedNormalizedArmKernel_eq
  measurable_physicalFreezeTestedArmMass from BoseEinstein.WarmTransportClosedMeasuredSelection

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "R" => RemainingArm F
local notation "U" => (R → s.FreezeArm)
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "S" => OpenArmLocalVertexFreezeGeometry.validRecords (G) Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeRecordDensity F v fill
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "norm" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill
local notation "ν" => s.warmTransportClosedSelectionReference F

/-- The same edge bound as the closed positive expansion, restricted to
records that have nonzero physical weight and nonzero tested masses. -/
def WarmTransportClosedSupportedMean (ε : ℝ) (z : Z) : Prop :=
  z ∈ S → weight z ≠ 0 → (∏ j : R, tested z j univ) ≠ 0 →
    ∀ e ∈ s.freezeCutoffEdges F r cap z.1.1, (∫ u, s.freezeMutualDeficit F v e
      (fun j ↦ u j.val) ∂norm z) ≤ ε

local notation "good" => s.WarmTransportClosedSupportedMean F v r reg clearance cap visitors fill

set_option maxHeartbeats 900000 in
theorem measurableSet_warmTransportClosedSupportedMean (ε : ℝ) : MeasurableSet {z | good ε z} := by
  let K := warmClosedNormalizedProductKernel s F v r reg clearance cap visitors fill
  let eMean (e : s.MutualEdge F) (z : Z) := ∫ u, s.freezeMutualDeficit F v e (fun j ↦ u j.val) ∂norm z
  have hK (p : Z) : K p = norm p :=
    congrArg Measure.pi (funext fun j ↦ warmClosedNormalizedArmKernel_eq s F v r reg clearance cap visitors fill j p)
  have hMean (e : s.MutualEdge F) : Measurable (eMean e) := by
    have h : Measurable (fun u : U ↦ s.freezeMutualDeficit F v e (fun j ↦ u j.val)) :=
      (s.measurable_freezeMutualDeficit F v e).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    have hPair := h.comp (measurable_snd : Measurable (Prod.snd : Z × U → U))
    have hInt := (hPair.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
    simpa only [hK, eMean, Function.comp_apply] using hInt
  have hValid : MeasurableSet S := (G).measurableSet_recordedSectionValid Finset.univ F s.physicalFreezeEnds
    s.measurable_physicalFreezeEnds fill
  have hWeight : MeasurableSet {p : Z | weight p = 0} :=
    measurableSet_eq_fun (s.measurable_physicalFreezeRecordDensity F v fill) measurable_const
  have hTest : MeasurableSet {p : Z | (∏ j : R, tested p j univ) = 0} :=
    measurableSet_eq_fun (Finset.measurable_prod _ fun j _ ↦ measurable_physicalFreezeTestedArmMass
      s F v r reg clearance cap visitors fill j) measurable_const
  have hEdge (e : s.MutualEdge F) : MeasurableSet {z : Z | e ∈ s.freezeCutoffEdges F r cap z.1.1} :=
    measurable_fst.fst (s.measurableSet_mem_freezeCutoffEdges F r cap e)
  have hEq : {z : Z | good ε z} =
      Sᶜ ∪ {p | weight p = 0} ∪ {p | (∏ j : R, tested p j univ) = 0} ∪
        ⋂ e : s.MutualEdge F, {p | e ∈ s.freezeCutoffEdges F r cap p.1.1}ᶜ ∪ {p | eMean e p ≤ ε} := by
    ext p
    simp only [WarmTransportClosedSupportedMean, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, eMean]
    have hAll : (∀ e ∈ s.freezeCutoffEdges F r cap p.1.1, eMean e p ≤ ε) ↔
        ∀ e : s.MutualEdge F, e ∉ s.freezeCutoffEdges F r cap p.1.1 ∨ eMean e p ≤ ε :=
      forall_congr' fun _ ↦ imp_iff_not_or
    change (_ → _ → _ → (∀ e ∈ s.freezeCutoffEdges F r cap p.1.1, eMean e p ≤ ε)) ↔
      _ ∨ (∀ e : s.MutualEdge F, e ∉ s.freezeCutoffEdges F r cap p.1.1 ∨ eMean e p ≤ ε)
    rw [hAll]
    tauto
  rw [hEq]
  exact ((hValid.compl.union hWeight).union hTest).union
    (MeasurableSet.iInter fun e ↦ (hEdge e).compl.union (measurableSet_le (hMean e) measurable_const))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Diagonal bounds on the actual root-removed references transfer to the
full closed positive law, so the auxiliary selection normalization uses
the same quantitative hypotheses as the opened comparison. -/
theorem warmTransportClosedSupportedMean_ae_of_one_diagonal (ε : ℝ)
    (root : s.Active) (hRoot : root ∉ F)
    (hOpen : ∀ ξ : X,
      s.OpenRootSupportedMeanBound (s.emptySelectionRootTag root F hRoot) v ξ ξ r reg clearance cap visitors fill ε) :
    ∀ᵐ z ∂ν, good ε z := by
  let t := s.emptySelectionRootTag root F hRoot
  let e := s.splitRootFreezeRecord F root
  let ρ := s.rootRemovedFreezeRecordMeasure F root
  let μ : Measure X := volume
  let Q : Set Z := {z | good ε z}
  have hQ : MeasurableSet Q := s.measurableSet_warmTransportClosedSupportedMean F v r reg clearance cap visitors fill ε
  have hPres : MeasurePreserving e ν (ρ.prod μ) := s.measurePreserving_splitRootFreezeRecord F root hRoot
  let _ : SigmaFinite ρ := IsFiniteMeasure.toSigmaFinite _
  have hSlice (ξ : X) : ∀ᵐ p ∂ρ, e.symm (p, ξ) ∈ Q := by
    filter_upwards [hOpen ξ] with p hp
    let z := e.symm (p, ξ)
    have hClose : attachFreezeRecord s root ξ F p = z := rfl
    change good ε z
    intro hS hW hTest edge hEdge
    have hBase : s.openRootPositiveFrozenBase t v ξ ξ r reg clearance cap visitors fill p ≠ 0 := by
      rw [s.openRootPositiveFrozenBase_eq_closed_diagonal v r reg clearance cap visitors fill t ξ p]
      change (S).indicator weight (attachFreezeRecord s root ξ F p) *
        (∏ j : R, tested (attachFreezeRecord s root ξ F p) j univ) ≠ 0
      rw [hClose, indicator_of_mem hS]
      exact mul_ne_zero hW hTest
    have hNorm := s.openRootNormalizedProductKernel_eq_closed_diagonal v r reg clearance cap visitors fill t ξ p
    change _ = norm (attachFreezeRecord s root ξ F p) at hNorm
    rw [hClose] at hNorm
    have hEdge' : edge ∈ s.openRootObservedCutoff t.root ξ r cap t.frozen p := hEdge
    have hBound := hp hBase edge hEdge'
    rw [← hNorm]
    exact hBound
  have hSwapped : ∀ᵐ p ∂μ.prod ρ, e.symm (p.2, p.1) ∈ Q :=
    (Measure.ae_prod_iff_ae_ae ((e.symm.measurable.comp measurable_swap) hQ)).mpr
      (Filter.Eventually.of_forall hSlice)
  have hSwap : MeasurePreserving Prod.swap (ρ.prod μ) (μ.prod ρ) := Measure.measurePreserving_swap
  have hJoint : ∀ᵐ p ∂ρ.prod μ, e.symm p ∈ Q := hSwap.quasiMeasurePreserving.ae hSwapped
  exact (hPres.quasiMeasurePreserving.ae hJoint).mono fun p hp ↦ by
    change p ∈ Q
    simpa only [e.symm_apply_apply] using hp

/-- A shared diagonal edge mean controls the original closed record. -/
theorem warmTransportClosedSupportedMean_ae_of_diagonal (ε : ℝ)
    (hOpen : ∀ (root : s.Active) (hFree : root ∉ F) (ξ : X),
      s.OpenRootSupportedMeanBound (s.emptySelectionRootTag root F hFree) v ξ ξ r reg clearance cap visitors fill ε) :
    ∀ᵐ z ∂ν, good ε z := by
  by_cases hFree : ∃ root : s.Active, root ∉ F
  · obtain ⟨root, hRoot⟩ := hFree
    exact s.warmTransportClosedSupportedMean_ae_of_one_diagonal F v r reg clearance cap visitors fill ε root hRoot
      (hOpen root hRoot)
  · exact Eventually.of_forall fun z _ _ _ edge _ ↦
      (hFree ⟨edge.out.1.val.1, edge.out.1.property⟩).elim

end
end BoseEinstein.OpenArmWholePeriodStitch

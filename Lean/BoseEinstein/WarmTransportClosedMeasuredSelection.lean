import BoseEinstein.WarmTransportClosedSelection
import BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

/-! The closed positive selection is a measurable density without a chosen root. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private weightedArmMass normalizeWeightedArm normalizeWeightedArm_eq_smul normalizeWeightedArm_isMarkov
  from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "A" => s.FreezeArm
local notation "R" => RemainingArm F
local notation "U" => (R → A)
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms G Finset.univ F s.physicalFreezeEnds fill
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill

private def warmClosedTrialArm (j : R) : Kernel Z A :=
  (s.liftedFreezeArmKernel j.val).comap Prod.fst measurable_fst

private instance (j : R) : IsMarkovKernel (s.warmClosedTrialArm F j) := by
  unfold warmClosedTrialArm
  infer_instance

private def warmClosedTestWeight (j : R) (p : Z × A) : ℝ≥0∞ :=
  {u : Z × A | u.2 ∈ allowed u.1 j}.indicator (s.physicalFreezeUnaryDensity F v j) p

private theorem measurable_warmClosedTestWeight (j : R) :
    Measurable (s.warmClosedTestWeight F v r reg clearance cap visitors fill j) :=
  (s.measurable_physicalFreezeUnaryDensity F v j).indicator
    (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem warmClosedTestWeight_le_one (j : R) (p : Z × A) :
    s.warmClosedTestWeight F v r reg clearance cap visitors fill j p ≤ 1 :=
  (indicator_le_self' (fun _ _ ↦ bot_le) p).trans (s.physicalFreezeUnaryDensity_le_one F v j p)

local notation "trial" => s.warmClosedTrialArm F
local notation "testW" => s.warmClosedTestWeight F v r reg clearance cap visitors fill
local notation "hTestW" => s.measurable_warmClosedTestWeight F v r reg clearance cap visitors fill

private theorem warmClosedTrialArm_withDensity (j : R) (p : Z) :
    ((trial j) p).withDensity (fun a ↦ testW j (p, a)) = tested p j := by
  have hAllowed : MeasurableSet (allowed p j) := measurable_prodMk_left (x := p)
    (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)
  have hEq : (fun a ↦ testW j (p, a)) = (allowed p j).indicator (fun a ↦ s.physicalFreezeUnaryDensity F v j (p, a)) := rfl
  rw [hEq, withDensity_indicator hAllowed]
  rfl

private theorem measurable_physicalFreezeTestedArmMass (j : R) : Measurable (fun p : Z ↦ tested p j univ) := by
  have hMeas : Measurable (weightedArmMass (trial j) (testW j)) := (hTestW j).lintegral_kernel_prod_right'
  convert hMeas using 1
  funext p
  rw [← warmClosedTrialArm_withDensity s F v r reg clearance cap visitors fill j p,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

private def warmClosedNormalizedArmKernel (j : R) : Kernel Z A := normalizeWeightedArm (trial j) (hTestW j)

private instance (j : R) : IsMarkovKernel (s.warmClosedNormalizedArmKernel F v r reg clearance cap visitors fill j) :=
  normalizeWeightedArm_isMarkov (trial j) (hTestW j) (s.warmClosedTestWeight_le_one F v r reg clearance cap visitors fill j)

private theorem warmClosedNormalizedArmKernel_eq (j : R) (p : Z) :
    s.warmClosedNormalizedArmKernel F v r reg clearance cap visitors fill j p =
      s.physicalFreezeNormalizedArm F v r reg clearance cap visitors fill p j := by
  have hMass : weightedArmMass (trial j) (testW j) p = tested p j univ := by
    rw [← warmClosedTrialArm_withDensity s F v r reg clearance cap visitors fill j p,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  by_cases hp : tested p j univ = 0
  · rw [physicalFreezeNormalizedArm, ite_eq_left hp]
    unfold warmClosedNormalizedArmKernel normalizeWeightedArm
    rw [Kernel.piecewise_apply, ite_eq_right]
    · rfl
    · exact not_not_intro (hMass.trans hp)
  · rw [physicalFreezeNormalizedArm, ite_eq_right hp]
    unfold warmClosedNormalizedArmKernel
    rw [normalizeWeightedArm_eq_smul _ _ _ (fun h ↦ hp (hMass.symm.trans h)), hMass,
      warmClosedTrialArm_withDensity s F v r reg clearance cap visitors fill j p]

private def warmClosedNormalizedProductKernel : Kernel Z U :=
  openArmProductKernel (s.warmClosedNormalizedArmKernel F v r reg clearance cap visitors fill)

private instance : IsMarkovKernel (s.warmClosedNormalizedProductKernel F v r reg clearance cap visitors fill) := by
  unfold warmClosedNormalizedProductKernel
  infer_instance

set_option maxHeartbeats 1000000 in
/-- The measured closed selection coefficient can be evaluated without
first assigning a distinguished free root. -/
theorem measurable_physicalFreezeSelectionWeight (q : ℝ) (sel : R → Bool) :
    Measurable (fun p : Z ↦ s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill p q sel) := by
  let K := s.warmClosedNormalizedProductKernel F v r reg clearance cap visitors fill
  let edges (p : Z) := s.freezeCutoffEdges F r cap p.1.1
  let E := s.MutualEdge F
  let g (H : Finset E) (p : Z) := cuttingLabelProbability (fun _ ↦ q) sel *
    armInteractionExpansion H (openArmSupport Sym2.toFinset) q
      (fun J ↦ ∫ u, ∏ e ∈ J, s.freezeMutualDeficit F v e (fun j ↦ u j.val) ∂K p) sel
  have hK (p : Z) : K p = s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill p :=
    congrArg Measure.pi (funext fun j ↦ warmClosedNormalizedArmKernel_eq s F v r reg clearance cap visitors fill j p)
  have hEq : (fun p ↦ s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill p q sel) =
      fun p ↦ g (edges p) p := by
    funext p
    unfold physicalFreezeSelectionWeight g
    rw [hK]
  rw [hEq]
  have hg (H : Finset E) : Measurable (g H) := by
    unfold g armInteractionExpansion
    refine measurable_const.mul (Finset.measurable_sum _ fun J _ ↦ ?_)
    split_ifs
    · apply measurable_const.mul
      have h : Measurable (fun u : U ↦ ∏ e ∈ J, s.freezeMutualDeficit F v e (fun j ↦ u j.val)) :=
        Finset.measurable_prod _ fun e _ ↦ (s.measurable_freezeMutualDeficit F v e).comp
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
      exact ((h.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
    · exact measurable_const
  have hEdge (e : E) : MeasurableSet {p | e ∈ edges p} :=
    measurable_fst.fst (s.measurableSet_mem_freezeCutoffEdges F r cap e)
  have hFibre (H : Finset E) : MeasurableSet {p | edges p = H} := by
    have hSet : {p | edges p = H} = ⋂ e : E, {p | e ∈ edges p ↔ e ∈ H} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact Finset.ext_iff
    rw [hSet]
    apply MeasurableSet.iInter
    intro e
    by_cases he : e ∈ H
    · simpa only [he, iff_true] using hEdge e
    · simp only [he, iff_false]
      exact (hEdge e).compl
  have hSum (p : Z) : g (edges p) p = ∑ H : Finset E, {y | edges y = H}.indicator (g H) p := by
    rw [Finset.sum_eq_single (edges p)]
    · exact (indicator_of_mem (show p ∈ {y | edges y = edges p} from rfl) _).symm
    · intro H _ hne
      exact indicator_of_notMem (show p ∉ {y | edges y = H} from Ne.symm hne) _
    · simp
  simp_rw [hSum]
  exact Finset.measurable_sum _ fun H _ ↦ (hg H).indicator (hFibre H)

theorem measurable_warmTransportClosedSelectionWeight (q : ℝ) (sel : R → Bool) :
    Measurable (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q sel) := by
  have hValid := (G).measurableSet_recordedSectionValid Finset.univ F s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  exact (((s.measurable_physicalFreezeRecordDensity F v fill).indicator hValid).mul
    (Finset.measurable_prod _ fun j _ ↦ measurable_physicalFreezeTestedArmMass s F v r reg clearance cap visitors fill j)).mul
    (s.measurable_physicalFreezeSelectionWeight F v r reg clearance cap visitors fill q sel).ennreal_ofReal

end
end BoseEinstein.OpenArmWholePeriodStitch

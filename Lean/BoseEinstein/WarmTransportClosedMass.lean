import BoseEinstein.WarmTransportClosedPositiveLaw
import BoseEinstein.OpenArmWholePeriodCanonicalBranches

/-! Exact mass normalization for the closed selected whole-period records. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "S[" F "]" => OpenArmLocalVertexFreezeGeometry.validRecords G Finset.univ F s.physicalFreezeEnds fill
local notation "weight" => s.physicalFreezeRecordDensity
local notation "tested" => fun F ↦ s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "normalized" => fun F ↦ s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill
local notation "law" => fun F ↦ s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "branch" => fun F ↦ s.physicalFreezeBranchLaw v r reg clearance cap visitors F fill

omit [DiscreteMeasurableSpace s.Arm] in
theorem fullyLiftedFreezeMeasure_univ_eq_fixedTwoCut (v : Interaction) :
    s.fullyLiftedFreezeMeasure v univ = fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second univ := by
  have h := congrArg (fun μ ↦ μ univ) (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v)
  rw [Measure.map_apply (measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) MeasurableSet.univ,
    Measure.map_apply ((s.measurable_reconstruct.comp s.measurable_projectFreezeSample).comp
      s.measurable_projectLiftedFreezeSample) MeasurableSet.univ, preimage_univ, preimage_univ] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The total selected-record mass, over all freezing outcomes, is exactly
the mass of the original fixed two-cut canonical branch. -/
theorem sum_warmTransportPhysicalClosedRecordLaw_univ_eq_fixedTwoCut
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ F : Tags, ∀ᵐ z ∂s.warmTransportClosedSelectionReference F.val,
      z ∈ S[F.val] → weight F.val v fill z ≠ 0 → (∏ j : RemainingArm F.val, tested F.val z j univ) ≠ 0 →
      ∀ e ∈ s.freezeCutoffEdges F.val r cap z.1.1, (∫ u, s.freezeMutualDeficit F.val v e
        (fun j ↦ u j.val) ∂normalized F.val z) ≤ ε) :
    (∑ F : Tags, ∑ sel : RemainingArm F.val → Bool, law F.val q sel univ) =
      fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second univ := by
  have hSel (F : Tags) : (∑ sel : RemainingArm F.val → Bool, law F.val q sel univ) = branch F.val univ := by
    have h := congrArg (fun μ ↦ μ univ)
      (s.sum_warmTransportPhysicalClosedRecordLaw_eq_marginal F.val v r reg clearance cap visitors fill hRange hr
        hε hq hq₁ hScale hSmall (hMean F))
    rw [Measure.finsetSum_apply, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h
  have hObs : Measurable (s.observePhysicalFreeze r reg clearance cap visitors fill) :=
    (G).measurable_observe Finset.univ s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hTag (F : Tags) : Measurable (tagFreezeOutcome (Ω := s.LiftedExterior) (A := s.FreezeArm) Finset.univ F) :=
    Measurable.of_le_map (iInf_le _ F)
  have hMass := congrArg (fun μ ↦ μ univ) (s.map_observePhysicalFreeze_eq_sum v r reg clearance cap visitors fill)
  rw [Measure.map_apply hObs MeasurableSet.univ, preimage_univ, Measure.finsetSum_apply] at hMass
  have hMap (F : Tags) : ((branch F.val).map (tagFreezeOutcome Finset.univ F)) univ = branch F.val univ := by
    rw [Measure.map_apply (hTag F) MeasurableSet.univ, preimage_univ]
  simp only [hMap] at hMass
  simp_rw [hSel]
  rw [← hMass]
  exact s.fullyLiftedFreezeMeasure_univ_eq_fixedTwoCut v

end OpenArmWholePeriodStitch

set_option maxHeartbeats 800000 in
/-- The common closed environment uses the two original factorials and
the actual canonical partition factor. -/
theorem wholePeriodCanonicalNormalization_mul_twoCutMass (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    wholePeriodCanonicalNormalization b v T *
      (∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles),
        fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a c univ) = 1 := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have h := congrArg (fun μ ↦ μ univ) (canonicalLoopMeasure_eq_twoCutSum b v T)
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply] at h
  have hMap (a c : Equiv.Perm (Fin b.particles)) :
      ((fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a c).map (fun p ↦ (a.symm * c, loopSampleRelabelSecondCut b a p))) univ =
        fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a c univ := by
    rw [Measure.map_apply (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable) MeasurableSet.univ,
      preimage_univ]
  simp_rw [hMap] at h
  rw [wholePeriodCanonicalNormalization, mul_assoc, mul_assoc]
  have hFac : 0 < (b.particles.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simpa only [ENNReal.ofReal_inv_of_pos hFac, ENNReal.ofReal_natCast] using h.symm

/-- Restoring the distinguished mark rate changes its intensity weight
back to the actual Bernoulli probability. -/
theorem ofReal_mul_wholePeriodCanonicalMarkWeight (b : Box) {α : ℝ} (hα : 0 < α)
    (mark : Fin b.particles → Bool) :
    ENNReal.ofReal α * wholePeriodCanonicalMarkWeight b α mark =
      ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) mark) := by
  rw [wholePeriodCanonicalMarkWeight, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top, one_mul]

theorem wholePeriodCanonicalNormalization_mul_markedTwoCutMass (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    wholePeriodCanonicalNormalization b v T *
      (∑ a : Equiv.Perm (Fin b.particles), ∑ c : Equiv.Perm (Fin b.particles), ∑ mark : Fin b.particles → Bool,
        ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) mark) *
          fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2) a c univ) = 1 := by
  have hBern : (∑ mark : Fin b.particles → Bool, ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) mark)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun mark _ ↦ cuttingLabelProbability_nonneg _
      (fun _ ↦ hα) (fun _ ↦ hα₁) mark), sum_cuttingLabelProbability, ENNReal.ofReal_one]
  simp_rw [← Finset.sum_mul, hBern, one_mul]
  exact wholePeriodCanonicalNormalization_mul_twoCutMass b v T hZ

end
end BoseEinstein

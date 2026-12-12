import BoseEinstein.WarmTransportTerminalMassSelectionPenalty
import BoseEinstein.WarmTransportLiftedTerminalCount
import BoseEinstein.CanonicalTerminalCountMean
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeReadout

/-! The warm candidate intensity is bounded by the original canonical phase-zero population. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
variable [Fintype s.Exposed] [Fintype s.Exterior]

set_option maxHeartbeats 1100000 in
/-- The phase-zero endpoint of an eligible physical arm is the same
original second-cut position after canonical relabelling. -/
theorem fullyLiftedFreezeMeasure_phaseZero_mem_eq_twoCut (v : Interaction) (i : s.Active)
    (U : Set (Torus b.side)) (hU : MeasurableSet U) :
    s.fullyLiftedFreezeMeasure v {p | s.physicalFreezeEnds p.1 i 0 ∈ U} =
      fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second {p | p.1.2 (s.first i.val) ∈ U} := by
  let Z := LabelledEndpoints b × WholePeriodPathArray b
  let f (z : Z) := z.1.2 (s.first i.val)
  have hProj : Measurable (fun z : Z ↦ z.1.2) := measurable_fst.snd
  have hf : Measurable f := (measurable_pi_apply (s.first i.val)).comp hProj
  have hMap : (s.fullyLiftedFreezeMeasure v).map s.reconstructPhysicalFreeze =
      (fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second).map
        (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) :=
    (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v).symm
  have hRead (p : s.LiftedFreezeSample) : s.physicalFreezeEnds p.1 i 0 = f (s.reconstructPhysicalFreeze p) := by
    rw [← s.physicalFreezeMark_vertex p i 0, s.physicalFreezeVertex_eq_reconstruct, s.physicalFreezeMark_index]
    exact relabelConfiguration_apply b s.first _ i.val
  simp_rw [hRead]
  change (s.fullyLiftedFreezeMeasure v) (s.reconstructPhysicalFreeze ⁻¹' (f ⁻¹' U)) = _
  rw [← Measure.map_apply s.measurable_reconstructPhysicalFreeze (hf hU), hMap,
    Measure.map_apply (measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) (hf hU)]
  rfl

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

open private warmTransportCanonicalStitchCandidateMass from BoseEinstein.WarmTransportTerminalMassSelectionPenalty
open private measurable_canonicalPhaseZeroPosition from BoseEinstein.CanonicalTerminalCountMean

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "I" => Fin b.particles
local notation "M" => (Fin b.particles → Bool)
local notation "twoCut" => fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2)
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "candidate" => warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors
local notation "mark" => wholePeriodCanonicalMarkWeight b

set_option maxHeartbeats 1800000 in
private theorem warmTransportCanonicalStitchCandidateMass_le_markedPhaseZero (a c : P) (m : M)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    candidate home U a c m ≤ ∑ i : I, if m (a i) then twoCut a c {p | p.1.2 (a i) ∈ U} else 0 := by
  let s := stitch a c m
  unfold warmTransportCanonicalStitchCandidateMass
  change (if h : Nonempty s.Active then _ else 0) ≤ _
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    rw [s.sum_warmTransportClosedCandidateTerminalMass_eq_lifted v r reg clearance cap visitors fill home U hHome hU]
    refine Finset.sum_le_sum_of_injOn (fun i : s.Active ↦ i.val) Subtype.val_injective.injOn
      (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ _ ↦ bot_le)
    intro i _
    have hMarked : m (a i.val) = true := (s.eligible i.val i.property).1
    rw [ite_eq_left hMarked]
    calc
      _ ≤ s.fullyLiftedFreezeMeasure v {p | s.physicalFreezeEnds p.1 i 0 ∈ U} :=
        measure_mono fun _ hp ↦ hp.1.1
      _ = _ := s.fullyLiftedFreezeMeasure_phaseZero_mem_eq_twoCut v i U hU
  · rw [dite_eq_right h]
    exact bot_le

private theorem sum_wholePeriodCanonicalMarkWeight_marked {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (i : I) :
    (∑ m : M, if m i then mark α m else 0) = 1 := by
  have h (m : M) : (if m i then mark α m else 0) = (ENNReal.ofReal α)⁻¹ *
    ENNReal.ofReal (if m i then cuttingLabelProbability (fun _ ↦ α) m else 0) := by
    cases m i <;> simp [wholePeriodCanonicalMarkWeight]
  simp_rw [h]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦
    ite_nonneg (cuttingLabelProbability_nonneg _ (fun _ ↦ hα.le) (fun _ ↦ hα₁) m) le_rfl),
    sum_cuttingLabelProbability_fixed, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]

set_option maxHeartbeats 2000000 in
/-- The exact canonical closed candidate mass is at most the ordinary
expected phase-zero vertex count in the terminal region. Bernoulli marking
cancels its inverse intensity factor exactly. -/
theorem wholePeriodCanonicalCandidateTerminalMass_le_phaseZeroCount
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U ≤
      ∑ i : I, canonicalLoopMeasure b v T ((canonicalPhaseZeroPosition b i) ⁻¹' U) := by
  have hBound (a c : P) : (∑ m : M, mark α m * candidate home U a c m) ≤
      ∑ i : I, twoCut a c {p | p.1.2 (a i) ∈ U} := by
    calc
      _ ≤ ∑ m : M, mark α m * ∑ i : I, if m (a i) then twoCut a c {p | p.1.2 (a i) ∈ U} else 0 := by
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl
          (warmTransportCanonicalStitchCandidateMass_le_markedPhaseZero b T k v r reg clearance cap visitors a c m home U hHome hU)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        let C := twoCut a c {p | p.1.2 (a i) ∈ U}
        have hFactor (m : M) : mark α m * (if m (a i) then C else 0) = (if m (a i) then mark α m else 0) * C := by
          cases m (a i) <;> simp
        change (∑ m : M, mark α m * (if m (a i) then C else 0)) = C
        simp_rw [hFactor]
        rw [← Finset.sum_mul, sum_wholePeriodCanonicalMarkWeight_marked b hα hα₁, one_mul]
  unfold wholePeriodCanonicalCandidateTerminalMass
  calc
    _ ≤ norm * ∑ a : P, ∑ c : P, ∑ i : I, twoCut a c {p | p.1.2 (a i) ∈ U} :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hBound a c)
    _ = _ := by
      have hMeas (i : I) := (measurable_canonicalPhaseZeroPosition b i) hU
      have hApply (i : I) : canonicalLoopMeasure b v T ((canonicalPhaseZeroPosition b i) ⁻¹' U) =
          norm * ∑ a : P, ∑ c : P, twoCut a c {p | p.1.2 (a i) ∈ U} := by
        have hF : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = (b.particles.factorial : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast]
        rw [canonicalLoopMeasure_eq_twoCutSum, wholePeriodCanonicalNormalization]
        simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, mul_assoc, hF]
        congr 1
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        rw [Measure.map_apply (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable) (hMeas i)]
        congr 1
        ext p
        exact Iff.of_eq (congrArg (· ∈ U) (relabelConfiguration_apply b a p.1.2 i))
      simp_rw [hApply, ← Finset.mul_sum]
      congr 1
      let g (a c : P) (i : I) := twoCut a c {p | p.1.2 (a i) ∈ U}
      change (∑ a : P, ∑ c : P, ∑ i : I, g a c i) = ∑ i : I, ∑ a : P, ∑ c : P, g a c i
      calc
        _ = ∑ a : P, ∑ i : I, ∑ c : P, g a c i := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
        _ = _ := Finset.sum_comm

set_option maxHeartbeats 1000000 in
/-- The marked candidate intensity is bounded by the original particle
density times terminal volume, uniformly in the allowed marking rate. -/
theorem wholePeriodCanonicalCandidateTerminalMass_le_density_mul_volume
    (hZ : 0 < interactionPartitionFunction b v T)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U ≤
      ENNReal.ofReal (((b.particles : ℝ) / b.side.val ^ 3) * (volume : Measure X).real U) := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let p := (volume : Measure X).real U / b.side.val ^ 3
  have hEach (i : I) : μ ((canonicalPhaseZeroPosition b i) ⁻¹' U) = ENNReal.ofReal p := by
    have h := canonicalPhaseZeroPosition_restrict_real b v T hZ i univ hU
    have hOne : μ.real univ = 1 := by simp [Measure.real_def]
    change μ.real ((canonicalPhaseZeroPosition b i) ⁻¹' U ∩ Prod.fst ⁻¹' univ) = p * μ.real (Prod.fst ⁻¹' univ) at h
    rw [preimage_univ, inter_univ, hOne, mul_one] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact congrArg ENNReal.ofReal h
  refine (wholePeriodCanonicalCandidateTerminalMass_le_phaseZeroCount b T k v r reg clearance cap visitors
    hα hα₁ home U hHome hU).trans_eq ?_
  change (∑ i : I, μ ((canonicalPhaseZeroPosition b i) ⁻¹' U)) = _
  simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg b.particles)]
  congr 1
  dsimp only [p]
  ring

end
end BoseEinstein

import BoseEinstein.WarmTransportObservedMoment
import BoseEinstein.WarmTransportJointPhysicalSelectionLoss

/-! Simultaneous selection losses under the canonical warm environment. -/

namespace BoseEinstein

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "B" => WarmTransportClosedBranch b
local notation "env" => WarmTransportClosedEnvironment b T k
local notation "X" => Torus b.side
local notation "st[" a "]" => wholePeriodCanonicalStitch b T k (Prod.fst a) (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a))
local notation "rec[" a "]" => WarmTransportClosedBranchRecord b T k a
local notation "sel[" a "]" => WarmTransportClosedSelectionRecord b T k a

/-- The available compact home pairs just before the auxiliary selection.
The count uses the same coordinates as the observed postselection law. -/
def warmTransportEnvironmentCandidateHomeCount (r : ℝ) (home : Set X) (z : env) : ℝ≥0∞ :=
  match z.2 with
  | .inl _ => 0
  | .inr p => (st[z.1]).warmTransportObservedTerminalCount p.1.1.val r (fun _ ↦ false) home univ p.2

theorem measurable_warmTransportEnvironmentCandidateHomeCount (r : ℝ) {home : Set X}
    (hHome : MeasurableSet home) : Measurable (warmTransportEnvironmentCandidateHomeCount b T k r home) :=
  measurable_deletionSigmaFamily fun a ↦ Measurable.sumElim measurable_const
    (measurable_deletionSigmaFamily fun j ↦ (st[a]).measurable_warmTransportObservedTerminalCount
      j.1.val r (fun _ ↦ false) hHome MeasurableSet.univ)

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "candidate" => warmTransportEnvironmentCandidateHomeCount b T k r
local notation "observed" => warmTransportEnvironmentObservedTerminalCount b T k r
local notation "branch" => warmTransportClosedBranchMeasure b T k v r reg clearance cap visitors
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors
local notation "μ" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors

/-- In the normalized canonical environment, all specified cells losing
their quota to the positive selection has a product-small probability. -/
theorem measure_warmTransportClosedEnvironment_quotaLoss_le {J : Type*} [Fintype J] [Nonempty J]
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {α ε q : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x)
    (home : J → Set X) (hHome : ∀ j, MeasurableSet (home j))
    (hDis : Pairwise fun j j' ↦ Disjoint (home j) (home j')) (quota : ℕ) :
    μ α q {z | ∀ j, (quota : ℝ≥0∞) ≤ candidate (home j) z ∧
      observed (home j) univ z < (quota : ℝ≥0∞)} ≤
        (ENNReal.ofReal (6 * (quota : ℝ) * q)) ^ Fintype.card J := by
  let E : Set env := {z | ∀ j, (quota : ℝ≥0∞) ≤ candidate (home j) z ∧
    observed (home j) univ z < (quota : ℝ≥0∞)}
  let d := (ENNReal.ofReal (6 * (quota : ℝ) * q)) ^ Fintype.card J
  let w (a : B) := wholePeriodCanonicalNormalization b v T *
    ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ (measurableSet_le measurable_const
      (measurable_warmTransportEnvironmentCandidateHomeCount b T k r (hHome j))).inter
      (measurableSet_lt (measurable_warmTransportEnvironmentObservedTerminalCount b T k r (hHome j)
        MeasurableSet.univ) measurable_const)
  let EBranch (a : B) : Set rec[a] := Sigma.mk a ⁻¹' E
  have hEBranch (a : B) : MeasurableSet (EBranch a) := (measurableEmbedding_deletionSigmaMk a).measurable hE
  have hBranch (a : B) : branch q a (EBranch a) ≤ d * branch q a univ := by
    by_cases h : Nonempty (st[a]).Active
    · let s := st[a]
      let fill := s.canonicalFreezeFill h.some
      let Tags := Finset.powerset (Finset.univ : Finset s.Active)
      let law (F : Tags) := s.warmTransportPhysicalClosedRecordLaw F.val v r reg clearance cap visitors fill q
      let miss (F : Tags) (sel : RemainingArm F.val → Bool) : Set (s.PhysicalFreezeBranchRecord F.val) :=
        {z | ∀ j, (quota : ℝ≥0∞) ≤ s.warmTransportObservedTerminalCount F.val r (fun _ ↦ false) (home j) univ z ∧
          s.warmTransportObservedTerminalCount F.val r sel (home j) univ z < (quota : ℝ≥0∞)}
      have hMeanF (F : Tags) : ∀ᵐ z ∂s.warmTransportClosedSelectionReference F.val,
          s.WarmTransportClosedSupportedMean F.val v r reg clearance cap visitors fill ε z :=
        wholePeriodCanonicalClosedSupportedMean_ae_of_diagonal b T k v r reg clearance cap visitors
          hMean a.1 a.2.1 a.2.2 F.val fill
      have hEval : branch q a (EBranch a) = ∑ F : Tags, ∑ sel : RemainingArm F.val → Bool, law F sel (miss F sel) := by
        rw [warmTransportClosedBranchMeasure, dite_eq_left h, Measure.map_apply measurable_inr (hEBranch a),
          deletionSigmaEnvironment, Measure.finsetSum_apply, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro F _
        apply Finset.sum_congr rfl
        intro sel _
        rw [one_smul, Measure.map_apply (measurableEmbedding_deletionSigmaMk (⟨F, sel⟩ :
          WarmTransportClosedSelectionIndex b T k a)).measurable (measurable_inr (hEBranch a))]
        rfl
      have hMass : ∑ F : Tags, ∑ sel : RemainingArm F.val → Bool, law F sel univ = branch q a univ := by
        rw [warmTransportClosedBranchMeasure, dite_eq_left h, Measure.map_apply measurable_inr MeasurableSet.univ,
          preimage_univ, deletionSigmaEnvironment_univ, Fintype.sum_sigma]
        simp only [one_mul]
        rfl
      rw [hEval, ← hMass, Finset.mul_sum]
      refine Finset.sum_le_sum fun F _ ↦ ?_
      rw [← Measure.finsetSum_apply, s.sum_warmTransportPhysicalClosedRecordLaw_eq_marginal F.val v r reg clearance
        cap visitors fill hRange hr hε hq hq₁ hScale hSmall (hMeanF F)]
      exact s.sum_warmTransportPhysicalClosedRecordLaw_quotaLoss_le F.val v r reg clearance cap visitors fill
        hRange hr hε hq hq₁ hScale hSmall (hMeanF F) home hHome hDis quota
    · have hEmpty : Sum.inl ⁻¹' EBranch a = (∅ : Set (st[a]).LiftedFreezeSample) := by
        ext p
        simp only [Set.mem_preimage, EBranch, E, mem_ofPred_eq, warmTransportEnvironmentCandidateHomeCount,
          warmTransportEnvironmentObservedTerminalCount, Set.mem_empty_iff_false]
        exact iff_false_intro fun hp ↦ (not_lt_of_ge (hp (Classical.choice inferInstance : J)).1)
          (hp (Classical.choice inferInstance : J)).2
      rw [warmTransportClosedBranchMeasure, dite_eq_right h, Measure.map_apply measurable_inl (hEBranch a), hEmpty,
        measure_empty]
      exact zero_le
  have hTotal : ∑ a : B, w a * branch q a univ = 1 := by
    rw [← deletionSigmaEnvironment_univ]
    exact (isProbabilityMeasure_warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors
      hZ hRange hr hα hα₁ hε hq hq₁ hScale hSmall hMean).measure_univ
  change deletionSigmaEnvironment w (branch q) E ≤ d
  rw [deletionSigmaEnvironment, Measure.finsetSum_apply]
  calc
    _ ≤ ∑ a : B, d * (w a * branch q a univ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurableEmbedding_deletionSigmaMk a).measurable hE]
      change w a * branch q a (EBranch a) ≤ d * (w a * branch q a univ)
      rw [mul_left_comm d (w a)]
      exact mul_le_mul' le_rfl (hBranch a)
    _ = d := by rw [← Finset.mul_sum, hTotal, mul_one]

end
end BoseEinstein

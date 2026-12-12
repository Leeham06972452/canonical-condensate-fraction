import BoseEinstein.WarmTransportEligibleCountLaw
import BoseEinstein.OpenArmExpansionRelabel

/-! # Marked canonical tests in the closed stitch labels -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "I" => Fin b.particles
local notation "P" => Equiv.Perm I
local notation "M" => I → Bool
local notation "twoCut" => fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2)
local notation "norm" => wholePeriodCanonicalNormalization b v T

set_option maxHeartbeats 1300000 in
/-- The independently marked loop law in the actual two-cut labels.
The Bernoulli weight is invariant under the first cut's permutation. -/
theorem lintegral_canonicalMarkedLoopMeasure_eq_stitchLabels
    (α : Icc (0 : ℝ) 1) (hZ : 0 < interactionPartitionFunction b v T)
    {f : CanonicalMarkedLoopSample b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂canonicalMarkedLoopMeasure b v T α) =
      norm * (∑ a : P, ∑ c : P, ∑ m : M, ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ (α : ℝ)) m) *
        ∫⁻ p, f ((a.symm * c, loopSampleRelabelSecondCut b a p), m ∘ a) ∂twoCut a c) := by
  let μ := canonicalLoopMeasure b v T
  let η : Measure M := markLaw α
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let weight (m : M) := ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ (α : ℝ)) m)
  let test (a c : P) (m : M) :=
    ∫⁻ p, f ((a.symm * c, loopSampleRelabelSecondCut b a p), m) ∂twoCut a c
  have hEval (m : M) :
      (∫⁻ p, f (p, m) ∂μ) = norm * ∑ a : P, ∑ c : P, test a c m := by
    have hMeasure : μ = norm • (∑ a : P, ∑ c : P, (twoCut a c).map
        (fun p ↦ (a.symm * c, loopSampleRelabelSecondCut b a p))) := by
      have hFac : 0 < (b.particles.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      simpa only [wholePeriodCanonicalNormalization, ENNReal.ofReal_inv_of_pos hFac, ENNReal.ofReal_natCast,
        smul_smul, mul_assoc] using canonicalLoopMeasure_eq_twoCutSum b v T
    rw [hMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
    simp_rw [lintegral_finsetSum_measure]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    exact lintegral_map (hf.comp (measurable_id.prodMk measurable_const))
      (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable)
  have hPerm (a c : P) :
      (∑ m : M, weight m * test a c m) = ∑ m : M, weight m * test a c (m ∘ a) := by
    let p : M ≃ M := Equiv.arrowCongr a.symm (Equiv.refl Bool)
    have hW (m : M) : weight (p m) = weight m := by
      change weight (m ∘ a) = weight m
      exact congrArg ENNReal.ofReal (cuttingLabelProbability_relabel a.symm (α : ℝ) m)
    calc
      _ = ∑ m : M, weight (p m) * test a c (p m) :=
        (p.sum_comp (fun m ↦ weight m * test a c m)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        rw [hW]
        rfl
  change (∫⁻ p, f p ∂μ.prod η) = _
  rw [lintegral_prod_symm' _ hf, lintegral_countable', tsum_fintype]
  change (∑ m : M, (∫⁻ p, f (p, m) ∂μ) * markLaw α {m}) = _
  simp_rw [hEval, markLaw_singleton_eq_cuttingLabelProbability]
  change (∑ m : M, (norm * ∑ a : P, ∑ c : P, test a c m) * weight m) = _
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [mul_comm (test a c _)]
  exact hPerm a c

end
end BoseEinstein

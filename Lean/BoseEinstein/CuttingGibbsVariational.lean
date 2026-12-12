import BoseEinstein.CuttingCollarEntropy
import BoseEinstein.CuttingGibbsEnergy
import BoseEinstein.IdealAnnulusBesselTrace

/-!
# Gibbs variational bound for the retained-sector trials

Comparing the trial probabilities with the normalized Boltzmann weights
bounds the free energy by their mean energy minus temperature times
entropy. For independent cells the same bound sums their local costs.
-/

namespace BoseEinstein

noncomputable section

/-- A discrete trial distribution of finite mean energy has finite
entropy and bounds the free energy from above. -/
theorem spectralFreeEnergy_le_meanEnergy_sub_entropy {I : Type*}
    (E p : I → ℝ) (T : Temperature) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    {A : ℝ} (hA : HasSum (fun i ↦ p i * E i) A) (hS : Summable (boltzmannWeight E T))
    (hZ : 0 < partitionFunction E T) :
    Summable (fun i ↦ Real.negMulLog (p i)) ∧
      -T.val * Real.log (partitionFunction E T) ≤ A - T.val * ∑' i, Real.negMulLog (p i) := by
  let Z := partitionFunction E T
  let q (i : I) := boltzmannWeight E T i / Z
  let f (i : I) := p i * -Real.log (q i) + q i - p i
  have hq (i : I) : 0 < q i := div_pos (boltzmannWeight_pos _ _ _) hZ
  have hQ : HasSum q 1 := by
    have h : HasSum q (Z / Z) := hS.hasSum.div_const Z
    rwa [div_self hZ.ne'] at h
  have hLog (i : I) : -Real.log (q i) = E i / T.val + Real.log Z := by
    unfold q boltzmannWeight
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  have hF : HasSum f (A / T.val + Real.log Z) := by
    have h := (((hA.div_const T.val).add (hP.mul_right (Real.log Z))).add hQ).sub hP
    convert h using 1
    · funext i
      simp only [f, hLog]
      ring
    · ring
  have hb (i : I) : Real.negMulLog (p i) ≤ f i := negMulLog_le_reference (hp i) (hq i)
  have hn (i : I) : 0 ≤ Real.negMulLog (p i) :=
    Real.negMulLog_nonneg (hp i) (le_hasSum hP i (fun j _ ↦ hp j))
  have hE := hF.summable.of_nonneg_of_le hn hb
  refine ⟨hE, ?_⟩
  have h := mul_le_mul_of_nonneg_left (hasSum_le hb hE.hasSum hF) T.property.le
  rw [mul_add, mul_comm T.val (A / T.val), div_mul_cancel₀ _ T.property.ne'] at h
  linarith only [h]

/-- When a physical partition function dominates the product of the
finite cell weights, their trial free-energy costs add. -/
theorem canonicalFreeEnergy_le_productTrialCost {I : Type*} [Fintype I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (b : Box) (v : Interaction) (T : Temperature) (E p : ∀ i, A i → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hP : ∀ i, ∑ a, p i a = 1)
    (hProd : (∏ i, ∑ a : A i, trialBoltzmannWeight T 1 (E i a)) ≤ interactionPartitionFunction b v T) :
    canonicalFreeEnergy b v T ≤
      ∑ i, ((∑ a, p i a * E i a) - T.val * ∑ a, Real.negMulLog (p i a)) := by
  let Z (i : I) := partitionFunction (E i) T
  have hZ (i : I) : 0 < Z i := by
    unfold Z partitionFunction
    rw [tsum_fintype]
    exact Finset.sum_pos (fun a _ ↦ boltzmannWeight_pos _ _ a) Finset.univ_nonempty
  have hW (i : I) (a : A i) : trialBoltzmannWeight T 1 (E i a) = boltzmannWeight (E i) T a := by
    simp [trialBoltzmannWeight, boltzmannWeight]
  have hE (i : I) : (∑ a : A i, trialBoltzmannWeight T 1 (E i a)) = Z i := by
    simp only [hW, Z, partitionFunction, tsum_fintype]
  simp_rw [hE] at hProd
  let Zb := interactionPartitionFunction b v T
  have hLog : Real.log (∏ i, Z i) ≤ Real.log Zb :=
    Real.log_le_log (Finset.prod_pos (fun i _ ↦ hZ i)) hProd
  rw [Real.log_prod (fun i _ ↦ (hZ i).ne')] at hLog
  have hF : canonicalFreeEnergy b v T ≤ ∑ i, -T.val * Real.log (Z i) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left hLog (neg_nonpos.2 T.property.le)
  refine hF.trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  have hPi : HasSum (p i) 1 := (hP i) ▸ hasSum_fintype (p i)
  have h := (spectralFreeEnergy_le_meanEnergy_sub_entropy (E i) (p i) T (hp i) hPi
    (hasSum_fintype (fun a ↦ p i a * E i a)) (hasSum_fintype (boltzmannWeight (E i) T)).summable (hZ i)).2
  simpa only [tsum_fintype] using h

end
end BoseEinstein

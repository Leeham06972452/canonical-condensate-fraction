import BoseEinstein.ExchangeFillingManyChartInputEntropy

/-! Free-energy balance for the finite collection of genuine spectral partial traces. -/

namespace BoseEinstein

open scoped ENNReal BigOperators
noncomputable section

open private exchangeFillingPiFiberEquiv from BoseEinstein.ExchangeFillingManyChartInputEntropy
open private FockSpectralTrial.fullSpectralShannon_hasSum from BoseEinstein.FockHusimiSpectralCost
open private exchangeFillingRescaledFreeEnergy_eq from BoseEinstein.ExchangeFillingEntropyWave

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {I : S → Type*}

set_option maxHeartbeats 1400000 in
/-- Exact reduced spectral marginals control the entropy of the joint
orthonormal state for any finite number of output arms. -/
theorem exchangeFillingManyArms_entropy_le {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : S → SideLength) (v : S → Interaction) (out : ∀ s, FockSpectralTrial (L s) (v s))
    (T : Temperature) (B : HilbertBasis (∀ s, I s) ℂ H)
    (ψ : J → H) (hψ : Orthonormal ℂ ψ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hE : Summable (fun a ↦ Real.negMulLog (p a))) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (M : ∀ s, ExchangeFillingMarginal (out s) B ψ p (Equiv.piSplitAt s I).symm) :
    (∑' a, Real.negMulLog (p a)) ≤ ∑ s, (out s).entropy := by
  let q (s : S) := localExchangeMarginalWeight B ψ p (Equiv.piSplitAt s I).symm
  have hQ (s : S) := hasSum_localExchangeMarginalWeight B ψ hψ.norm_eq_one p hp hP (Equiv.piSplitAt s I).symm
  have hS (s : S) := (M s).entropy_hasSum T (hOut s)
  have hF (s : S) (i : I s) : HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ spectralBasisWeights B ψ p x.val) (q s i) := by
    apply (exchangeFillingPiFiberEquiv I s i).hasSum_iff.mp
    exact (hQ s).1 i
  exact (spectralShannonEntropy_le_finiteBasisMarginals B ψ hψ p hp hP hE q
    (fun s ↦ (hQ s).2) (fun s ↦ (hS s).summable) hF).trans_eq
      (Finset.sum_congr rfl fun s _ ↦ (hS s).tsum_eq)

set_option maxHeartbeats 1300000 in
/-- Finite-arm exchange free energy with the exact product input entropy
and true output partial traces. The same statement permits kinetic costs
and any saved physical interaction on the output side. -/
theorem exchangeFillingManyArms_freeEnergy_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L₀ : A → SideLength) (v₀ : A → Interaction) (input : ∀ a, FockSpectralTrial (L₀ a) (v₀ a))
    (L : S → SideLength) (v : S → Interaction) (out : ∀ s, FockSpectralTrial (L s) (v s))
    {β cost saved : ℝ} (hβ : 0 < β)
    (B : HilbertBasis (∀ s, I s) ℂ H)
    (ψ : (∀ a, (input a).FullSpectralIndex) → H) (hψ : Orthonormal ℂ ψ)
    (hIn : ∀ a, Summable (input a).weightedSectorEnergy) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (hEnergy : rescaledKineticCoefficient * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + saved ≤
      rescaledKineticCoefficient * (∑ a, ∑' n, (input a).weightedSectorEnergy n) + cost)
    (M : ∀ s, ExchangeFillingMarginal (out s) B ψ (fun x ↦ ∏ a, (input a).fullSpectralWeight (x a))
      (Equiv.piSplitAt s I).symm) :
    (∑ s, (out s).rescaledFreeEnergy hβ) + saved ≤ (∑ a, (input a).rescaledFreeEnergy hβ) + cost := by
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  let p (x : ∀ a, (input a).FullSpectralIndex) := ∏ a, (input a).fullSpectralWeight (x a)
  have hW₀ (a : A) (i : (input a).FullSpectralIndex) : 0 ≤ (input a).fullSpectralWeight i := (input a).fullSpectralWeight_nonneg i
  have hW (a : A) := (input a).fullSpectralWeight_hasSum
  have hE (a : A) := FockSpectralTrial.fullSpectralShannon_hasSum (input a) T (hIn a)
  have hPE := hasSum_exchangeFillingFiniteProductEntropy (fun a ↦ (input a).fullSpectralWeight) hW₀ hW
    (fun a ↦ (hE a).summable)
  have hS := exchangeFillingManyArms_entropy_le L v out T B ψ hψ p
    (fun x ↦ Finset.prod_nonneg fun a _ ↦ hW₀ a (x a))
    (hasSum_exchangeFillingFiniteProductWeight (fun a ↦ (input a).fullSpectralWeight) hW₀ hW)
    hPE.summable hOut M
  rw [hPE.tsum_eq] at hS
  simp_rw [(hE _).tsum_eq] at hS
  simp only [exchangeFillingRescaledFreeEnergy_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hFactor : 0 ≤ rescaledKineticCoefficient * (β * rescaledKineticCoefficient)⁻¹ :=
    mul_nonneg rescaledKineticCoefficient_pos.le (inv_nonneg.mpr (mul_pos hβ rescaledKineticCoefficient_pos).le)
  have hEntropy := mul_le_mul_of_nonneg_left hS hFactor
  nlinarith only [hEnergy, hEntropy]

end
end BoseEinstein

import BoseEinstein.ExchangeFillingManyChartSpectralBasis

/-! Entropy of the actual measured and number-graded rank-one marginals. -/
namespace BoseEinstein

open MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

open private exchangeFillingPiFiberEquiv from BoseEinstein.ExchangeFillingManyChartInputEntropy
open private FockSpectralTrial.fullSpectralShannon_hasSum from BoseEinstein.FockHusimiSpectralCost
open private exchangeFillingRescaledFreeEnergy_eq from BoseEinstein.ExchangeFillingEntropyWave

/-- Inserting zero coordinates for the complement of a reduced spectrum
preserves its exact Shannon entropy. -/
theorem hasSum_insert_reducedSpectralEntropy {J K : Type*} {w : J → ℝ} {E : ℝ}
    (inc : J ↪ K) (hE : HasSum (fun a ↦ Real.negMulLog (w a)) E) :
    HasSum (fun i : K ↦ Real.negMulLog (∑' a, if inc a = i then w a else 0)) E := by
  apply (inc.injective.hasSum_iff (f := fun i ↦ Real.negMulLog (∑' a, if inc a = i then w a else 0)) ?_).mp
  · refine hE.congr_fun fun a ↦ ?_
    change Real.negMulLog (∑' b, if inc b = inc a then w b else 0) = Real.negMulLog (w a)
    rw [tsum_eq_single a, ite_eq_left rfl]
    intro b hb
    exact ite_eq_right (fun h ↦ hb (inc.injective h))
  · intro i hi
    simp [show ∀ a, inc a ≠ i from fun a h ↦ hi ⟨a, h⟩]

variable {S A : Type*} [Fintype S] [Fintype A] {I : S → Type*}

set_option maxHeartbeats 1300000 in
/-- In a common product basis that resolves every number block, the rank-one
spectral readouts suffice for the many-arm entropy balance, including unused
position directions of the ambient configuration spaces. -/
theorem exchangeFillingManyArms_entropy_le_of_diagonals {J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : S → SideLength) (v : S → Interaction) (out : ∀ s, FockSpectralTrial (L s) (v s))
    (T : Temperature) (B : HilbertBasis (∀ s, I s) ℂ H)
    (ψ : J → H) (hψ : Orthonormal ℂ ψ) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hE : Summable (fun a ↦ Real.negMulLog (p a))) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (inc : ∀ s, (out s).FullSpectralIndex ↪ I s)
    (hDiag : ∀ s i, localExchangeMarginalWeight B ψ p (Equiv.piSplitAt s I).symm i =
      ∑' a, if inc s a = i then (out s).fullSpectralWeight a else 0) :
    (∑' a, Real.negMulLog (p a)) ≤ ∑ s, (out s).entropy := by
  let q (s : S) := localExchangeMarginalWeight B ψ p (Equiv.piSplitAt s I).symm
  have hQ (s : S) := hasSum_localExchangeMarginalWeight B ψ hψ.norm_eq_one p hp hP (Equiv.piSplitAt s I).symm
  have hS (s : S) : HasSum (fun i ↦ Real.negMulLog (q s i)) (out s).entropy := by
    exact (hasSum_insert_reducedSpectralEntropy (inc s)
      (FockSpectralTrial.fullSpectralShannon_hasSum (out s) T (hOut s))).congr_fun
      fun i ↦ congrArg Real.negMulLog (hDiag s i)
  have hF (s : S) (i : I s) : HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ spectralBasisWeights B ψ p x.val) (q s i) := by
    apply (exchangeFillingPiFiberEquiv I s i).hasSum_iff.mp
    exact (hQ s).1 i
  exact (spectralShannonEntropy_le_finiteBasisMarginals B ψ hψ p hp hP hE q
    (fun s ↦ (hQ s).2) (fun s ↦ (hS s).summable) hF).trans_eq
      (Finset.sum_congr rfl fun s _ ↦ (hS s).tsum_eq)

set_option maxHeartbeats 1200000 in
/-- The simultaneous free-energy inequality can use the exact reduced
rank-one weights of the actual graded occupation space. -/
theorem exchangeFillingManyArms_freeEnergy_le_of_diagonals {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L₀ : A → SideLength) (v₀ : A → Interaction) (input : ∀ a, FockSpectralTrial (L₀ a) (v₀ a))
    (L : S → SideLength) (v : S → Interaction) (out : ∀ s, FockSpectralTrial (L s) (v s))
    {β cost saved : ℝ} (hβ : 0 < β)
    (B : HilbertBasis (∀ s, I s) ℂ H)
    (ψ : (∀ a, (input a).FullSpectralIndex) → H) (hψ : Orthonormal ℂ ψ)
    (hIn : ∀ a, Summable (input a).weightedSectorEnergy) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (hEnergy : rescaledKineticCoefficient * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + saved ≤
      rescaledKineticCoefficient * (∑ a, ∑' n, (input a).weightedSectorEnergy n) + cost)
    (inc : ∀ s, (out s).FullSpectralIndex ↪ I s)
    (hDiag : ∀ s i, localExchangeMarginalWeight B ψ (fun x ↦ ∏ a, (input a).fullSpectralWeight (x a))
        (Equiv.piSplitAt s I).symm i = ∑' a, if inc s a = i then (out s).fullSpectralWeight a else 0) :
    (∑ s, (out s).rescaledFreeEnergy hβ) + saved ≤ (∑ a, (input a).rescaledFreeEnergy hβ) + cost := by
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  let p (x : ∀ a, (input a).FullSpectralIndex) := ∏ a, (input a).fullSpectralWeight (x a)
  have hW₀ (a : A) (i : (input a).FullSpectralIndex) : 0 ≤ (input a).fullSpectralWeight i := (input a).fullSpectralWeight_nonneg i
  have hW (a : A) := (input a).fullSpectralWeight_hasSum
  have hE (a : A) := FockSpectralTrial.fullSpectralShannon_hasSum (input a) T (hIn a)
  have hPE := hasSum_exchangeFillingFiniteProductEntropy (fun a ↦ (input a).fullSpectralWeight) hW₀ hW
    (fun a ↦ (hE a).summable)
  have hS := exchangeFillingManyArms_entropy_le_of_diagonals L v out T B ψ hψ p
    (fun x ↦ Finset.prod_nonneg fun a _ ↦ hW₀ a (x a))
    (hasSum_exchangeFillingFiniteProductWeight (fun a ↦ (input a).fullSpectralWeight) hW₀ hW)
    hPE.summable hOut inc hDiag
  rw [hPE.tsum_eq] at hS
  simp_rw [(hE _).tsum_eq] at hS
  simp only [exchangeFillingRescaledFreeEnergy_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hFactor : 0 ≤ rescaledKineticCoefficient * (β * rescaledKineticCoefficient)⁻¹ :=
    mul_nonneg rescaledKineticCoefficient_pos.le (inv_nonneg.mpr (mul_pos hβ rescaledKineticCoefficient_pos).le)
  have hEntropy := mul_le_mul_of_nonneg_left hS hFactor
  nlinarith only [hEnergy, hEntropy]

end
end BoseEinstein

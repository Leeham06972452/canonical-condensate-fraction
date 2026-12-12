import Mathlib.Analysis.InnerProductSpace.l2Space
import BoseEinstein.IdealAnnulusSpectralEntropy
import BoseEinstein.FockNumberEntropy

/-!
# Entropy comparison in a number-adapted basis

Parseval and Bessel give the row and column bounds of the Born matrix.
Measuring in the eigenbasis fitted to the number blocks can only increase
the entropy of the spectral weights.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

/-- The probabilities obtained by measuring spectral weights in a basis. -/
def spectralBasisWeights {ι Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis Ω ℂ H) (ψ : ι → H) (p : ι → ℝ) (n : Ω) : ℝ :=
  ∑' i, p i * ‖basis.repr (ψ i) n‖ ^ 2

set_option maxHeartbeats 650000 in
theorem spectralShannonEntropy_le_basisWeights {ι Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis Ω ℂ H) (ψ : ι → H) (hψ : Orthonormal ℂ ψ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hS : Summable (fun i ↦ Real.negMulLog (p i)))
    (hQ : Summable (fun n ↦ Real.negMulLog (spectralBasisWeights basis ψ p n))) :
    spectralShannonEntropy p ≤ spectralShannonEntropy (spectralBasisWeights basis ψ p) := by
  let A (i : ι) (n : Ω) := ‖basis.repr (ψ i) n‖ ^ 2
  let q := spectralBasisWeights basis ψ p
  have hA (i : ι) (n : Ω) : 0 ≤ A i n := sq_nonneg _
  have hRows (i : ι) : HasSum (A i) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (basis.repr (ψ i))
    simpa [A, Real.rpow_two, hψ.norm_eq_one i] using h
  have hCols (n : Ω) : Summable (fun i ↦ A i n) ∧ (∑' i, A i n) ≤ 1 := by
    have h (s : Finset ι) : (∑ i ∈ s, A i n) ≤ 1 := by
      simp_rw [A, HilbertBasis.repr_apply_apply, norm_inner_symm (𝕜 := ℂ) (basis n)]
      exact (hψ.sum_inner_products_le (basis n)).trans_eq
        (by rw [basis.orthonormal.norm_eq_one n, one_pow])
    have hs := summable_of_sum_le (fun i ↦ hA i n) h
    exact ⟨hs, hs.tsum_le_of_sum_le h⟩
  have hA₁ (i : ι) (n : Ω) : A i n ≤ 1 :=
    le_hasSum (hRows i) n (fun j _ ↦ hA i j)
  have hMix (n : Ω) : HasSum (fun i ↦ p i * A i n) (q n) :=
    (hP.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (hA i n))
      (fun i ↦ mul_le_of_le_one_right (hp i) (hA₁ i n))).hasSum
  have hp₁ (i : ι) : p i ≤ 1 := le_hasSum hP i (fun j _ ↦ hp j)
  have hq₀ (n : Ω) : 0 ≤ q n := tsum_nonneg (fun i ↦ mul_nonneg (hp i) (hA i n))
  have hq₁ (n : Ω) : q n ≤ 1 :=
    hasSum_le (fun i ↦ mul_le_of_le_one_right (hp i) (hA₁ i n)) (hMix n) hP
  have hE := shannonEntropy_le_of_measurement_matrix p q A hp hp₁ hq₀ hq₁ hA hRows hCols hMix hS hQ
  unfold spectralShannonEntropy
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.negMulLog_nonneg (hp i) (hp₁ i)) hS,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.negMulLog_nonneg (hq₀ n) (hq₁ n)) hQ]
  exact ENNReal.ofReal_le_ofReal hE

/-- With a basis indexed by number blocks, the measured spectral entropy
splits into the entropy within the sectors and the number-weight entropy. -/
theorem spectralShannonEntropy_le_dephased_number_sectors {ι H : Type*} {Ω : ℕ → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis (Σ n, Ω n) ℂ H) (ψ : ι → H) (hψ : Orthonormal ℂ ψ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hS : Summable (fun i ↦ Real.negMulLog (p i)))
    (hQ : Summable (fun n ↦ Real.negMulLog (spectralBasisWeights basis ψ p n)))
    (a : ℕ → ℝ) (u : (n : ℕ) → Ω n → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hA : HasSum a 1)
    (hu : ∀ n i, 0 ≤ u n i) (hU : ∀ n, HasSum (u n) 1)
    (hBlocks : ∀ x, spectralBasisWeights basis ψ p x = a x.1 * u x.1 x.2) :
    spectralShannonEntropy p ≤
      spectralShannonEntropy a + ∑' n, ENNReal.ofReal (a n) * spectralShannonEntropy (u n) := by
  have h := spectralShannonEntropy_le_basisWeights basis ψ hψ p hp hP hS hQ
  rw [show spectralBasisWeights basis ψ p = (fun x ↦ a x.1 * u x.1 x.2) from funext hBlocks,
    spectralShannonEntropy_number_sectors a u ha hA hu hU] at h
  exact h

end
end BoseEinstein

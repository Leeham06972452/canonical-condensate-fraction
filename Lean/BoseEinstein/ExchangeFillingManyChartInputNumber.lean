import BoseEinstein.ExchangeFillingManyChartInputMoments

/-! The actual multichart Gibbs number law has finite first and second moments. -/
namespace BoseEinstein

open scoped Classical ENNReal BigOperators
noncomputable section

/-- Each independent Gibbs factor's square number moment controls the total
finite-family number square, which bounds the output form-domain costs. -/
theorem summable_exchangeFillingFiniteProductNumber_sq
    {S : Type*} [Fintype S] {I : S → Type*}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1)
    (N : ∀ s, I s → ℕ) (hN : ∀ s, Summable (fun i ↦ q s i * (N s i : ℝ) ^ 2)) :
    Summable (fun x : ∀ t, I t ↦ (∏ t, q t (x t)) * ((∑ s, N s (x s) : ℕ) : ℝ) ^ 2) := by
  let P (x : ∀ t, I t) := ∏ t, q t (x t)
  have hs := (hasSum_exchangeFillingFiniteProductWeight_mul_sum q hq hQ
    (fun s i ↦ (N s i : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) _ (fun s ↦ (hN s).hasSum)).summable
  apply (hs.mul_right (Fintype.card S : ℝ)).of_nonneg_of_le (fun x ↦ mul_nonneg
    (Finset.prod_nonneg (fun t _ ↦ hq t (x t))) (sq_nonneg _))
  intro x
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : S ↦ (1 : ℝ)) (fun s ↦ (N s (x s) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hC
  change P x * ((∑ s, N s (x s) : ℕ) : ℝ) ^ 2 ≤ (P x * ∑ s, (N s (x s) : ℝ) ^ 2) * (Fintype.card S : ℝ)
  rw [Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_left hC (Finset.prod_nonneg (fun t _ ↦ hq t (x t)))).trans_eq (by ring)

/-- The actual total number mean is the sum of independent Gibbs means. -/
theorem hasSum_exchangeFillingFiniteProductNumber
    {S : Type*} [Fintype S] {I : S → Type*}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1)
    (N : ∀ s, I s → ℕ) (mean : S → ℝ) (hN : ∀ s, HasSum (fun i ↦ q s i * (N s i : ℝ)) (mean s)) :
    HasSum (fun x : ∀ t, I t ↦ (∏ t, q t (x t)) * ((∑ s, N s (x s) : ℕ) : ℝ)) (∑ s, mean s) := by
  simp only [Nat.cast_sum]
  exact hasSum_exchangeFillingFiniteProductWeight_mul_sum q hq hQ (fun s i ↦ (N s i : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) mean hN

end
end BoseEinstein

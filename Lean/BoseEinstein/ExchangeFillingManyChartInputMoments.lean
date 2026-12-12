import BoseEinstein.ExchangeFillingManyChartInputEntropy

/-! Exact observables and finite number moments of the independent multichart Gibbs input. -/
namespace BoseEinstein

open scoped Classical ENNReal BigOperators
noncomputable section

open private piWeight_splitAt from BoseEinstein.ExchangeFillingManyChartInputEntropy
open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

/-- An observable of an actual chart input has its original spectral expectation
in the complete product of all independent Gibbs weights. -/
theorem hasSum_exchangeFillingFiniteProductWeight_mul_coordinate
    {S : Type*} [Fintype S] {I : S → Type*}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1)
    (s : S) (G : I s → ℝ) (hG : ∀ i, 0 ≤ G i) {a : ℝ}
    (hObs : HasSum (fun i ↦ q s i * G i) a) :
    HasSum (fun x : ∀ t, I t ↦ (∏ t, q t (x t)) * G (x s)) a := by
  let R := {t : S // t ≠ s}
  let r (x : ∀ t : R, I t.val) := ∏ t : R, q t.val (x t)
  have hRem : HasSum r 1 := hasSum_exchangeFillingFiniteProductWeight
    (fun t : R ↦ q t.val) (fun t ↦ hq t.val) (fun t ↦ hQ t.val)
  have hProd := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (hq s i) (hG i))
    (fun x ↦ Finset.prod_nonneg fun t _ ↦ hq t.val (x t)) hObs hRem
  rw [mul_one] at hProd
  apply (Equiv.piSplitAt s I).symm.hasSum_iff.mp
  refine hProd.congr_fun ?_
  intro x
  have h : (Equiv.piSplitAt s I).symm x s = x.1 := by simp
  rw [Function.comp_apply, piWeight_splitAt q s x, h]
  ring

/-- Additive observables on the actual multichart Gibbs product have the sum
of their independent spectral expectations. -/
theorem hasSum_exchangeFillingFiniteProductWeight_mul_sum
    {S : Type*} [Fintype S] {I : S → Type*}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1)
    (G : ∀ s, I s → ℝ) (hG : ∀ s i, 0 ≤ G s i) (a : S → ℝ)
    (hObs : ∀ s, HasSum (fun i ↦ q s i * G s i) (a s)) :
    HasSum (fun x : ∀ t, I t ↦ (∏ t, q t (x t)) * ∑ s, G s (x s)) (∑ s, a s) := by
  refine (hasSum_sum (fun s (_ : s ∈ Finset.univ) ↦
    hasSum_exchangeFillingFiniteProductWeight_mul_coordinate q hq hQ s (G s) (hG s) (hObs s))).congr_fun ?_
  intro x
  exact Finset.mul_sum Finset.univ (fun s ↦ G s (x s)) (∏ t, q t (x t))

end
end BoseEinstein

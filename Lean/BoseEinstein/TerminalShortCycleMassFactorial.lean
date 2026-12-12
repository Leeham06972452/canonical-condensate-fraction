import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Exponential sum over cycle multiplicities

After removal of a collection of short cycles, the factorial for the
multiplicity of each length gives a truncated exponential series.
-/

namespace BoseEinstein

open scoped BigOperators ENNReal

/-- A nonnegative cycle activity for each length gives a product of truncated
exponential series. Restrictions on the total selected particle count can
be expressed by `profiles`. -/
theorem shortCycleFactorialProfileSum_le_exp
    {K : Type*} [Fintype K] {N : ℕ} (profiles : Finset (K → Fin (N + 1)))
    (activity : K → ℝ) (hnonneg : ∀ k, 0 ≤ activity k) :
    (∑ n ∈ profiles, ∏ k, activity k ^ (n k : ℕ) / ((n k : ℕ).factorial : ℝ)) ≤
      Real.exp (∑ k, activity k) := by
  classical
  let f (k : K) (n : ℕ) := activity k ^ n / (n.factorial : ℝ)
  have hf (k : K) (n : ℕ) : 0 ≤ f k n := by
    dsimp [f]
    exact div_nonneg (pow_nonneg (hnonneg k) _) (by positivity)
  have hsum (k : K) : (∑ n : Fin (N + 1), f k n) ≤ Real.exp (activity k) := by
    have hExp : HasSum (f k) (Real.exp (activity k)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (activity k)
    rw [Fin.sum_univ_eq_sum_range]
    exact (hExp.summable.sum_le_tsum _ (fun n _ ↦ hf k n)).trans_eq hExp.tsum_eq
  calc
    _ ≤ ∑ n : K → Fin (N + 1), ∏ k, f k (n k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ profiles)
        (fun n _ _ ↦ Finset.prod_nonneg (fun k _ ↦ hf k (n k)))
    _ = ∏ k, ∑ n : Fin (N + 1), f k n :=
      (Fintype.prod_sum (fun k (n : Fin (N + 1)) ↦ f k n)).symm
    _ ≤ ∏ k, Real.exp (activity k) :=
      Finset.prod_le_prod₀ (fun k _ ↦ Finset.sum_nonneg (fun n _ ↦ hf k n)) (fun k _ ↦ hsum k)
    _ = _ := (Real.exp_sum Finset.univ activity).symm

/-- The finite-profile estimate in the nonnegative integral codomain. -/
theorem shortCycleFactorialProfileSum_le_exp_ennreal
    {K : Type*} [Fintype K] {N : ℕ} (profiles : Finset (K → Fin (N + 1)))
    (activity : K → ℝ≥0∞) (hfinite : ∀ k, activity k ≠ ⊤) :
    (∑ n ∈ profiles, ∏ k, activity k ^ (n k : ℕ) / ((n k : ℕ).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp (∑ k, (activity k).toReal)) := by
  let a (k : K) := (activity k).toReal
  have hterm (k : K) (n : ℕ) :
      ENNReal.ofReal (a k ^ n / (n.factorial : ℝ)) = activity k ^ n / (n.factorial : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfinite k), ENNReal.ofReal_natCast]
  have hnonneg (k : K) (n : ℕ) : 0 ≤ a k ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (by positivity)
  have hcast : ENNReal.ofReal (∑ n ∈ profiles, ∏ k, a k ^ (n k : ℕ) / ((n k : ℕ).factorial : ℝ)) =
      ∑ n ∈ profiles, ∏ k, activity k ^ (n k : ℕ) / ((n k : ℕ).factorial : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ Finset.prod_nonneg (fun k _ ↦ hnonneg k (n k)))]
    apply Finset.sum_congr rfl
    intro n _
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hnonneg k (n k))]
    exact Finset.prod_congr rfl (fun k _ ↦ hterm k (n k))
  rw [← hcast]
  exact ENNReal.ofReal_le_ofReal (shortCycleFactorialProfileSum_le_exp profiles a
    (fun _ ↦ ENNReal.toReal_nonneg))

end BoseEinstein

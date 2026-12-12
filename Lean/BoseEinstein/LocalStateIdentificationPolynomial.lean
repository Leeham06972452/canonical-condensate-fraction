import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# Separation by coherent diagonals for polynomial densities

After division by the Gaussian weight, coherent diagonals of finite
occupation cutoffs are polynomials in the mode coordinates and their
conjugates. Evaluation on conjugate pairs determines the polynomial.
-/

namespace BoseEinstein

open MvPolynomial

/-- Evaluation at pairs `(zᵢ, conj zᵢ)` determines a multivariate polynomial
in two sets of mode coordinates. -/
theorem mvPolynomial_eq_of_eval_conj {ι : Type*}
    {P Q : MvPolynomial (ι ⊕ ι) ℂ}
    (h : ∀ z : ι → ℂ,
      eval (Sum.elim z (fun i ↦ starRingEnd ℂ (z i))) P =
        eval (Sum.elim z (fun i ↦ starRingEnd ℂ (z i))) Q) : P = Q := by
  let forward : ι ⊕ ι → MvPolynomial (ι ⊕ ι) ℂ := Sum.elim
    (fun i ↦ X (.inl i) + Complex.I • X (.inr i))
    (fun i ↦ X (.inl i) - Complex.I • X (.inr i))
  let inverse : ι ⊕ ι → MvPolynomial (ι ⊕ ι) ℂ := Sum.elim
    (fun i ↦ (1 / 2 : ℂ) • (X (.inl i) + X (.inr i)))
    (fun i ↦ (Complex.I / 2) • (X (.inr i) - X (.inl i)))
  have hIHalf : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    calc
      _ = (Complex.I * Complex.I) / 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hinverse : (fun j ↦ aeval inverse (forward j)) = X := by
    funext j
    cases j <;> simp only [forward, inverse, Sum.elim_inl, Sum.elim_inr, map_add, map_sub,
      map_smul, aeval_X, smul_smul, hIHalf] <;> module
  have hInjective : Function.Injective (aeval (R := ℂ) forward) := by
    refine Function.LeftInverse.injective (g := aeval (R := ℂ) inverse) (fun p ↦ ?_)
    rw [comp_aeval_apply, hinverse, aeval_X_left_apply]
  apply hInjective
  apply MvPolynomial.funext_set (fun _ ↦ Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  let z (i : ι) := x (.inl i) + Complex.I * x (.inr i)
  have hReal (j : ι ⊕ ι) : starRingEnd ℂ (x j) = x j := by
    obtain ⟨r, hr⟩ := hx j (Set.mem_univ _)
    rw [← hr]
    simp
  have hCoordinates : (fun j ↦ aeval x (forward j)) =
      Sum.elim z (fun i ↦ starRingEnd ℂ (z i)) := by
    funext j
    cases j with
    | inl i => simp [forward, z]
    | inr i => simp [forward, z, hReal, sub_eq_add_neg]
  have hae : aeval x (aeval forward P) = aeval x (aeval forward Q) := by
    rw [comp_aeval_apply, comp_aeval_apply, hCoordinates]
    simpa only [aeval_eq_eval] using h z
  simpa only [aeval_eq_eval] using hae

end BoseEinstein

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Centered Gaussian moments through order four

The centered Gaussian moment-generating function gives the real
moments used in the circular complex noise calculation.
-/

namespace BoseEinstein

open ProbabilityTheory MeasureTheory Filter
open scoped NNReal Topology

noncomputable section

theorem integrable_centeredGaussian_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x)
    (μ := gaussianReal 0 v) (by simp) n

private theorem centeredGaussian_exp_derivatives (v : ℝ) :
    let E := fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2)
    iteratedDeriv 2 E 0 = v ∧ iteratedDeriv 3 E 0 = 0 ∧ iteratedDeriv 4 E 0 = 3 * v ^ 2 := by
  let E (t : ℝ) := Real.exp (v * t ^ 2 / 2)
  let P (t : ℝ) := v * t
  let P₂ (t : ℝ) := v + P t ^ 2
  let P₃ (t : ℝ) := (3 * v) * P t + P t ^ 3
  have hE (t : ℝ) : HasDerivAt E (P t * E t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul v).div_const 2
    exact h.exp.congr_deriv (by dsimp only [E, P, id_eq]; norm_num; ring)
  have hP (t : ℝ) : HasDerivAt P v t := by
    simpa only [P, id_eq, mul_one] using (hasDerivAt_id t).const_mul v
  have hD₁ : deriv E = fun t ↦ P t * E t := funext fun t ↦ (hE t).deriv
  have hD₂ : deriv (fun t ↦ P t * E t) = fun t ↦ P₂ t * E t := by
    funext t
    change deriv (P * E) t = _
    rw [((hP t).mul (hE t)).deriv]
    dsimp only [P₂]
    ring
  have hD₃ : deriv (fun t ↦ P₂ t * E t) = fun t ↦ P₃ t * E t := by
    have hP₂ (t : ℝ) : HasDerivAt P₂ (2 * P t * v) t := by
      simpa only [P₂, Pi.pow_apply, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one] using
        ((hP t).pow 2).const_add v
    funext t
    change deriv (P₂ * E) t = _
    rw [((hP₂ t).mul (hE t)).deriv]
    dsimp only [P₂, P₃]
    ring
  have hD₄ : deriv (fun t ↦ P₃ t * E t) 0 = 3 * v ^ 2 := by
    have hP₃ : HasDerivAt P₃ ((3 * v) * v + 3 * P 0 ^ 2 * v) 0 := by
      convert (((hP 0).const_mul (3 * v)).add ((hP 0).pow 3)) using 1
    change deriv (P₃ * E) 0 = _
    rw [(hP₃.mul (hE 0)).deriv]
    simp only [P, E, P₃, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, Real.exp_zero, mul_one, zero_mul, add_zero]
    ring
  change iteratedDeriv 2 E 0 = v ∧ iteratedDeriv 3 E 0 = 0 ∧ iteratedDeriv 4 E 0 = 3 * v ^ 2
  have hi₂ : iteratedDeriv 2 E = fun t ↦ P₂ t * E t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD₁, hD₂]
  have hi₃ : iteratedDeriv 3 E = fun t ↦ P₃ t * E t := by
    rw [iteratedDeriv_succ, hi₂, hD₃]
  have hi₄ : iteratedDeriv 4 E 0 = 3 * v ^ 2 := by
    rw [iteratedDeriv_succ, hi₃, hD₄]
  refine ⟨?_, ?_, hi₄⟩
  · rw [hi₂]
    simp [P₂, P, E]
  · rw [hi₃]
    simp [P₃, P, E]

/-- The centered Gaussian second, third, and fourth moments. -/
theorem centeredGaussian_power_moments (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) ∧
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = 0 ∧
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h (n : ℕ) : (∫ x : ℝ, x ^ n ∂gaussianReal 0 v) =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
    calc
      _ = iteratedDeriv n (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 := by
        simpa only [Pi.pow_apply] using
          (iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 v) (by simp) n).symm
      _ = _ := by rw [mgf_fun_id_gaussianReal]; simp only [zero_mul, zero_add]
  rw [h 2, h 3, h 4]
  exact centeredGaussian_exp_derivatives (v : ℝ)

end
end BoseEinstein

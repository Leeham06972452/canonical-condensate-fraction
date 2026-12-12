import BoseEinstein.LocalCubeSobolevSix
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A second-order Sobolev supremum estimate in dimension three
-/

namespace BoseEinstein

open FourierTransform MeasureTheory
open scoped Real SchwartzMap Laplacian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1500000 in
/-- The whole-space supremum bound in dimension three, in terms of
the squared norm of the Bessel potential of order two. -/
theorem schwartz_norm_sq_le_integral_bessel_two (hE : Module.finrank ℝ E = 3)
    (f : 𝓢(E, ℂ)) (x : E) :
    ‖f x‖ ^ 2 ≤
      (∫ k : E, ((1 + ‖k‖ ^ 2 : ℝ)⁻¹) ^ 2) *
        ∫ y, ‖f y - ((2 * π) ^ 2 : ℝ)⁻¹ • (Δ f) y‖ ^ 2 := by
  let c : ℝ := (2 * π) ^ 2
  let D : 𝓢(E, ℂ) := f - c⁻¹ • (Δ f)
  let a (k : E) : ℝ := (1 + ‖k‖ ^ 2)⁻¹
  let b (k : E) : ℝ := ‖(𝓕 D) k‖
  have hc : c ≠ 0 := ne_of_gt (by dsimp only [c]; positivity)
  have h₁ (k : E) : 0 < (1 + ‖k‖ ^ 2 : ℝ) := by positivity
  have ha₀ (k : E) : 0 ≤ a k := (inv_pos.2 (h₁ k)).le
  have hb₀ (k : E) : 0 ≤ b k := norm_nonneg _
  have ha : Continuous a := (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun k ↦ (h₁ k).ne')
  have hb : Continuous b := (𝓕 D).continuous.norm
  have ha₂ : Integrable (fun k ↦ a k ^ 2) := by
    have hDim : (Module.finrank ℝ E : ℝ) < 4 := by rw [hE]; norm_num
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E)) hDim
    have heq (k : E) : (1 + ‖k‖ ^ 2 : ℝ) ^ (-(4 : ℝ) / 2) = a k ^ 2 := by
      rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (h₁ k).le, Real.rpow_two]
      exact inv_pow _ 2 |>.symm
    simpa only [heq] using h
  have hb₂ : Integrable (fun k ↦ b k ^ 2) := (𝓕 D).memLp 2 |>.integrable_norm_pow (by norm_num)
  have hFourier (k : E) : (𝓕 D) k = (1 + ‖k‖ ^ 2 : ℝ) • (𝓕 f) k := by
    have hTemp : (fun k : E ↦ ‖k‖ ^ 2).HasTemperateGrowth := by fun_prop
    dsimp only [D]
    have hSub : 𝓕 (f - c⁻¹ • (Δ f)) = 𝓕 f - 𝓕 (c⁻¹ • (Δ f)) :=
      (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
    rw [hSub, fourier_smul, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
      SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq]
    simp only [sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hTemp, smul_smul]
    have hc' : c⁻¹ * (-(2 * π) ^ 2 : ℝ) = -1 := by change c⁻¹ * -c = -1; field_simp [hc]
    rw [hc', neg_mul, one_mul, neg_smul, sub_neg_eq_add, add_smul, one_smul]
  have hProduct (k : E) : a k * b k = ‖(𝓕 f) k‖ := by
    dsimp only [a, b]
    rw [hFourier, norm_smul, Real.norm_of_nonneg (h₁ k).le, ← mul_assoc,
      inv_mul_cancel₀ (h₁ k).ne', one_mul]
  have hInversion : ‖f x‖ ≤ ∫ k, ‖(𝓕 f) k‖ := by
    have h := SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 f) (-x)
    have hEq : (𝓕 (𝓕 f)) (-x) = f x := by
      have hInv : 𝓕⁻ ((𝓕 f) : 𝓢(E, ℂ)) = f := fourierInv_fourier_eq f
      rw [SchwartzMap.fourierInv_apply_eq] at hInv
      exact congrArg (fun g : 𝓢(E, ℂ) ↦ g x) hInv
    rw [hEq, SchwartzMap.norm_toLp_one] at h
    exact h
  have h := hInversion.trans (by
    simp_rw [← hProduct]
    exact integral_mul_le_sqrt_mul_sqrt ha₀ hb₀ ha.aestronglyMeasurable hb.aestronglyMeasurable ha₂ hb₂)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))] at hs
  change ‖f x‖ ^ 2 ≤ (∫ k, a k ^ 2) * ∫ k, ‖(𝓕 D) k‖ ^ 2 at hs
  rwa [SchwartzMap.integral_norm_sq_fourier] at hs

end
end BoseEinstein

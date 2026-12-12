import Mathlib

/-!
# Affinity of deletion laws

This is the measure-theoretic deduction at the end of Section 11. The
total variation norm of the difference of two densities is their \(L^1\)
distance. An equal-mass pair with small \(L^1\) distance has large affinity.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def densityAffinity (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  ∫ x, Real.sqrt (f x * g x) ∂μ

private theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  apply (sq_le_sq₀ (le_min ha hb) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg ha hb), pow_two]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

private theorem sqrt_mul_le_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
  rw [Real.sq_sqrt (mul_nonneg ha hb)]
  nlinarith [sq_nonneg (a - b)]

private theorem half_add_sub_abs (a b : ℝ) : (a + b - |a - b|) / 2 = min a b := by
  by_cases h : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · have h' : b ≤ a := le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h']
    ring

theorem affinity_ge_of_integrable {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) :
    ((∫ x, f x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |f x - g x| ∂μ) / 2 ≤
      densityAffinity μ f g := by
  have hint : Integrable (fun x ↦ Real.sqrt (f x * g x)) μ := by
    refine ((hf.add hg).div_const 2).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)) ?_
    filter_upwards [hf₀, hg₀] with x hx hy
    simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_mul_le_mean hx hy
  have herr : Integrable (fun x ↦ |f x - g x|) μ := (hf.sub hg).abs
  have hsum : Integrable (fun x ↦ f x + g x) μ := hf.add hg
  have hdiff : Integrable (fun x ↦ (f x + g x - |f x - g x|) / 2) μ :=
    ((hf.add hg).sub herr).div_const 2
  calc
    ((∫ x, f x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |f x - g x| ∂μ) / 2 =
        ∫ x, (f x + g x - |f x - g x|) / 2 ∂μ := by
      rw [integral_div, integral_sub hsum herr, integral_add hf hg]
    _ ≤ densityAffinity μ f g := by
      apply integral_mono_ae hdiff hint
      filter_upwards [hf₀, hg₀] with x hx hy
      rw [half_add_sub_abs]
      exact min_le_sqrt_mul hx hy

/-- From a common mass and an \(L^1\) bound to the square-root affinity. -/
theorem affinity_ge_common_mass_sub {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) {m δ : ℝ}
    (hmf : ∫ x, f x ∂μ = m) (hmg : ∫ x, g x ∂μ = m)
    (hδ : (∫ x, |f x - g x| ∂μ) ≤ δ) :
    m - δ / 2 ≤ densityAffinity μ f g := by
  have h := affinity_ge_of_integrable hf hg hf₀ hg₀
  rw [hmf, hmg] at h
  linarith

/-- A second moment under a probability law bounds the \(L^1\) error. -/
theorem integral_abs_le_sqrt_secondMoment [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : Ω ↦ zero_le_one))
    (Eventually.of_forall (fun x ↦ norm_nonneg (f x)))
    (memLp_const (1 : ℝ)) (by simpa using hf.norm)
  simpa only [one_mul, Real.norm_eq_abs, sq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow,
    one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] using h

end
end BoseEinstein

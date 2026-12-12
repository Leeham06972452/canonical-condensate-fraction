import BoseEinstein.LocalStateIdentificationHusimi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The thermal Husimi characteristic function

In Section 4.3, the independent reference outcomes contribute Gaussian
factors to the limiting characteristic function.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

private theorem integral_husimi_gaussian_characteristic {p : ℝ} (hp : 0 < p) (a : ℂ) :
    (∫ z : ℂ, ((p / Real.pi * Real.exp (-p * ‖z‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * ((starRingEnd ℂ z * a).im : ℂ) * Complex.I)) =
        (Real.exp (-‖a‖ ^ 2 / p) : ℂ) := by
  have hInner (z : ℂ) : ⟪-Complex.I * a, z⟫_ℝ = (starRingEnd ℂ z * a).im := by
    rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply']
    change ((starRingEnd ℂ (-Complex.I * a)) * z).re = _
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hRe : 0 < (p : ℂ).re := by simpa only [Complex.ofReal_re] using hp
  have hIntegral := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hRe (2 * Complex.I)
    (-Complex.I * a)
  have hIntegrand (z : ℂ) :
      ((p / Real.pi * Real.exp (-p * ‖z‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * ((starRingEnd ℂ z * a).im : ℂ) * Complex.I) =
      ((p / Real.pi : ℝ) : ℂ) *
        Complex.exp (-(p : ℂ) * (‖z‖ : ℂ) ^ 2 + (2 * Complex.I) * (⟪-Complex.I * a, z⟫_ℝ : ℂ)) := by
    rw [hInner, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hIntegrand, integral_const_mul, hIntegral]
  have hFinrank : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  rw [hFinrank, Nat.cast_ofNat, show (2 : ℂ) / 2 = 1 by norm_num,
    Complex.cpow_one, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hExponent : (2 * Complex.I) ^ 2 * (‖a‖ : ℂ) ^ 2 / (4 * (p : ℂ)) =
      ((-‖a‖ ^ 2 / p : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hConst : ((p / Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) / (p : ℂ)) = 1 := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hExponent, ← Complex.ofReal_exp, ← mul_assoc, hConst, one_mul]

/-- The characteristic factor of a single ideal Husimi outcome in the phase
convention of Section 4.3. -/
theorem integral_geometricHusimi_characteristic {p : unitInterval} (hp : p ≠ 0) (a : ℂ) :
    (∫ z, Complex.exp (2 * ((starRingEnd ℂ z * a).im : ℂ) * Complex.I)
        ∂diagonalHusimiMeasure (fun n ↦ geometricMeasure p {n})) =
      (Real.exp (-‖a‖ ^ 2 / (p : ℝ)) : ℂ) := by
  have hpNe : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hpPos := lt_of_le_of_ne p.property.1 hpNe.symm
  have hdNonneg (z : ℂ) : 0 ≤ (p : ℝ) / Real.pi * Real.exp (-(p : ℝ) * ‖z‖ ^ 2) := by
    positivity
  rw [diagonalHusimiMeasure_geometric hp, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hdNonneg _), Complex.real_smul] using
    integral_husimi_gaussian_characteristic hpPos a

theorem isProbabilityMeasure_geometricHusimi {p : unitInterval} (hp : p ≠ 0) :
    IsProbabilityMeasure (diagonalHusimiMeasure (fun n ↦ geometricMeasure p {n})) := by
  apply isProbabilityMeasure_diagonalHusimiMeasure
  simp_rw [geometricMeasure_singleton hp]
  have h := hasSum_one_geometricMeasure hp
  rw [← ENNReal.ofReal_tsum_of_nonneg (geometricMeasure_nonneg p) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

/-- The independent thermal Husimi outcomes on a finite set of modes give
the characteristic factor used when replacing the upper modes by their
ideal reference law. -/
theorem integral_geometricHusimi_characteristic_pi {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0) (a : ι → ℂ) :
    (∫ z : ι → ℂ, Complex.exp (∑ i, 2 * ((starRingEnd ℂ (z i) * a i).im : ℂ) * Complex.I)
      ∂Measure.pi (fun i ↦ diagonalHusimiMeasure (fun n ↦ geometricMeasure (p i) {n}))) =
        (Real.exp (-(∑ i, ‖a i‖ ^ 2 / (p i : ℝ))) : ℂ) := by
  let μ (i : ι) := diagonalHusimiMeasure (fun n ↦ geometricMeasure (p i) {n})
  let (i : ι) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_geometricHusimi (hp i)
  let F (i : ι) (z : ℂ) := Complex.exp (2 * ((starRingEnd ℂ z * a i).im : ℂ) * Complex.I)
  have hMode (i : ι) : (∫ z, F i z ∂μ i) = (Real.exp (-‖a i‖ ^ 2 / (p i : ℝ)) : ℂ) :=
    integral_geometricHusimi_characteristic (hp i) (a i)
  simp_rw [Complex.exp_sum]
  change (∫ z : ι → ℂ, ∏ i, F i (z i) ∂Measure.pi μ) = _
  rw [integral_fintype_prod_eq_prod F]
  simp_rw [hMode, Complex.ofReal_exp, ← Complex.exp_sum, ← Complex.ofReal_sum, neg_div,
    Finset.sum_neg_distrib]

end BoseEinstein

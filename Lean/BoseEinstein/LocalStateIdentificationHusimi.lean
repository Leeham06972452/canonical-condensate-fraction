import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Geometric

/-!
# One-mode Husimi densities

Section 4.3 uses the number-state Husimi densities for the extra unit of
second moment in each measured mode and for the Gaussian reference law.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Husimi density with respect to complex Lebesgue measure in number state `n`. -/
def numberStateHusimiDensity (n : ℕ) (z : ℂ) : ℝ :=
  Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * n) / (Real.pi * (n.factorial : ℝ))

theorem numberStateHusimiDensity_nonneg (n : ℕ) (z : ℂ) :
    0 ≤ numberStateHusimiDensity n z := by
  unfold numberStateHusimiDensity
  positivity

theorem numberStateHusimiDensity_continuous (n : ℕ) :
    Continuous (numberStateHusimiDensity n) := by
  unfold numberStateHusimiDensity
  fun_prop

private theorem integral_husimi_radial (n : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ 2)) =
      Real.pi * (n.factorial : ℝ) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ↑(2 * n : ℕ))
    (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * n)))
  rw [show ((↑(2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show 2 * Real.pi / 2 = Real.pi by ring] at h
  simpa only [Real.rpow_natCast, Real.rpow_two] using h

private def unitPhaseRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ := by
  have hNe : ζ ≠ 0 := by
    intro h
    simp [h] at hζ
  refine
    { toLinearEquiv :=
        { toFun := fun z ↦ ζ * z
          invFun := fun z ↦ ζ⁻¹ * z
          left_inv := fun z ↦ by simp [hNe]
          right_inv := fun z ↦ by simp [hNe]
          map_add' := fun x y ↦ mul_add ζ x y
          map_smul' := ?_ }
      norm_map' := ?_ }
  · intro a z
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  · intro z
    simp [hζ]

/-- Gaussian monomial orthogonality in the one-mode coherent-state
resolution of the identity, before division by `π` and the factorials. -/
theorem integral_husimi_monomial (m n : ℕ) :
    (∫ z : ℂ, z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      if m = n then (Real.pi * (n.factorial : ℝ) : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst m
    have hpow (z : ℂ) : z ^ n * (starRingEnd ℂ z) ^ n = (‖z‖ ^ (2 * n) : ℝ) := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
    simp_rw [hpow, ← Complex.ofReal_mul, integral_complex_ofReal, integral_husimi_radial]
    simp
  · simp only [hmn, ↓reduceIte]
    let θ : ℝ := Real.pi / ((m : ℝ) - (n : ℝ))
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hNorm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    let R := unitPhaseRotation ζ hNorm
    have hθ : ((m : ℂ) - (n : ℂ)) * (θ : ℂ) = Real.pi := by
      have hdiff : (m : ℂ) - (n : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
      dsimp [θ]
      push_cast
      field_simp [hdiff]
    have hConj : starRingEnd ℂ ζ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      simp [ζ, ← Complex.exp_conj]
    have hPhase : ζ ^ m * (starRingEnd ℂ ζ) ^ n = -1 := by
      rw [hConj]
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show (m : ℂ) * ((θ : ℂ) * Complex.I) + (n : ℂ) * (-((θ : ℂ) * Complex.I)) =
        (((m : ℂ) - (n : ℂ)) * (θ : ℂ)) * Complex.I by ring, hθ, Complex.exp_pi_mul_I]
    let f (z : ℂ) : ℂ := z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ)
    have hRot (z : ℂ) : f (R z) = -f z := by
      change f (ζ * z) = -f z
      dsimp only [f]
      rw [norm_mul, hNorm, one_mul, map_mul, mul_pow, mul_pow]
      calc
        _ = (ζ ^ m * (starRingEnd ℂ ζ) ^ n) *
            (z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by ring
        _ = _ := by simp [hPhase]
    have hInt := R.measurePreserving.integral_comp
      R.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
    simp_rw [hRot, integral_neg] at hInt
    change (∫ z, f z) = 0
    linear_combination (-1 / 2 : ℂ) * hInt

theorem integral_numberStateHusimiDensity (n : ℕ) :
    (∫ z : ℂ, numberStateHusimiDensity n z) = 1 := by
  simp_rw [numberStateHusimiDensity, mul_comm (Real.exp _), div_eq_mul_inv]
  rw [integral_mul_const, integral_husimi_radial, mul_inv_cancel₀ (by positivity)]

theorem integral_numberStateHusimiDensity_norm_sq (n : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ 2 * numberStateHusimiDensity n z) = (n : ℝ) + 1 := by
  calc
    _ = (∫ z : ℂ, ‖z‖ ^ (2 * (n + 1)) * Real.exp (-‖z‖ ^ 2)) /
          (Real.pi * (n.factorial : ℝ)) := by
      rw [← integral_div]
      congr 1
      funext z
      rw [numberStateHusimiDensity, mul_div_assoc, Nat.mul_add, mul_one, pow_add]
      ring
    _ = _ := by
      rw [integral_husimi_radial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- The outcome law of the one-mode Husimi measurement in a number state. -/
def numberStateHusimiMeasure (n : ℕ) : Measure ℂ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (numberStateHusimiDensity n z))

instance (n : ℕ) : IsProbabilityMeasure (numberStateHusimiMeasure n) where
  measure_univ := by
    have h := integral_numberStateHusimiDensity n
    have hint := integrable_of_integral_eq_one h
    rw [numberStateHusimiMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (numberStateHusimiDensity_nonneg n)), h, ENNReal.ofReal_one]

theorem lintegral_numberStateHusimiMeasure_norm_sq (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂numberStateHusimiMeasure n) = (n : ℝ≥0∞) + 1 := by
  have h := integral_numberStateHusimiDensity_norm_sq n
  have hint : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * numberStateHusimiDensity n z) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  have h_nonneg (z : ℂ) : 0 ≤ ‖z‖ ^ 2 * numberStateHusimiDensity n z :=
    mul_nonneg (sq_nonneg _) (numberStateHusimiDensity_nonneg n z)
  rw [numberStateHusimiMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (numberStateHusimiDensity_continuous n).measurable.ennreal_ofReal
    (by fun_prop : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)))]
  simp_rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (numberStateHusimiDensity n _)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall h_nonneg), h,
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- A one-mode state diagonal in the occupation basis yields a mixture of
number-state outcome laws. -/
def diagonalHusimiMeasure (weight : ℕ → ℝ≥0∞) : Measure ℂ :=
  Measure.sum (fun n ↦ weight n • numberStateHusimiMeasure n)

theorem isProbabilityMeasure_diagonalHusimiMeasure {weight : ℕ → ℝ≥0∞}
    (hweight : ∑' n, weight n = 1) : IsProbabilityMeasure (diagonalHusimiMeasure weight) := by
  constructor
  rw [diagonalHusimiMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simpa using hweight

/-- The Husimi outcome has squared norm expectation equal to the mean
occupation plus one, also when the occupation expectation is infinite. -/
theorem lintegral_diagonalHusimiMeasure_norm_sq {weight : ℕ → ℝ≥0∞}
    (hweight : ∑' n, weight n = 1) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂diagonalHusimiMeasure weight) =
      (∑' n : ℕ, weight n * n) + 1 := by
  simp_rw [diagonalHusimiMeasure, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_numberStateHusimiMeasure_norm_sq, smul_eq_mul, mul_add, mul_one, ENNReal.tsum_add,
    hweight]

/-- Mixing the number-state densities with geometric occupation weights gives
the circular complex Gaussian density of variance `1 / p`. -/
theorem hasSum_numberStateHusimiDensity_geometric (p : unitInterval) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (p : ℝ) * (1 - (p : ℝ)) ^ n * numberStateHusimiDensity n z)
      ((p : ℝ) / Real.pi * Real.exp (-(p : ℝ) * ‖z‖ ^ 2)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((1 - (p : ℝ)) * ‖z‖ ^ 2)).mul_left
    ((p : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext n
    rw [numberStateHusimiDensity, mul_pow, ← pow_mul]
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

theorem integral_geometric_numberStateHusimiDensity {p : unitInterval} (hp : p ≠ 0) (z : ℂ) :
    (∫ n, numberStateHusimiDensity n z ∂geometricMeasure p) =
      (p : ℝ) / Real.pi * Real.exp (-(p : ℝ) * ‖z‖ ^ 2) := by
  rw [integral_geometricMeasure hp]
  simpa only [smul_eq_mul, mul_comm ((p : ℝ))] using
    (hasSum_numberStateHusimiDensity_geometric p z).tsum_eq

/-- The ideal one-mode reference, measured in the occupation basis and then
with the corresponding Husimi outcome law, has the circular Gaussian law. -/
theorem diagonalHusimiMeasure_geometric {p : unitInterval} (hp : p ≠ 0) :
    diagonalHusimiMeasure (fun n ↦ geometricMeasure p {n}) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal
        ((p : ℝ) / Real.pi * Real.exp (-(p : ℝ) * ‖z‖ ^ 2))) := by
  let d (n : ℕ) (z : ℂ) := ENNReal.ofReal (numberStateHusimiDensity n z)
  have hd (n : ℕ) : Measurable (d n) :=
    (numberStateHusimiDensity_continuous n).measurable.ennreal_ofReal
  let f (n : ℕ) : ℂ → ℝ≥0∞ := geometricMeasure p {n} • d n
  have hf (n : ℕ) : Measurable (f n) := by
    change Measurable (fun z ↦ geometricMeasure p {n} * d n z)
    exact measurable_const.mul (hd n)
  calc
    _ = Measure.sum (fun n ↦ volume.withDensity (f n)) := by
      unfold diagonalHusimiMeasure
      congr 1
      funext n
      exact (withDensity_smul (μ := volume) (geometricMeasure p {n}) (hd n)).symm
    _ = volume.withDensity (∑' n, f n) := (withDensity_tsum hf).symm
    _ = _ := by
      congr 1
      funext z
      rw [Pi.tsum_apply (Pi.summable.2 fun _ ↦ ENNReal.summable)]
      have hs := hasSum_numberStateHusimiDensity_geometric p z
      have hterm (n : ℕ) : f n z =
          ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n * numberStateHusimiDensity n z) := by
        simp only [f, d, Pi.smul_apply, smul_eq_mul, geometricMeasure_singleton hp,
          ← ENNReal.ofReal_mul (geometricMeasure_nonneg p n), mul_comm ((p : ℝ))]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg
        (mul_nonneg p.property.1 (pow_nonneg (sub_nonneg.2 p.property.2) _))
        (numberStateHusimiDensity_nonneg n z)) hs.summable, hs.tsum_eq]

end

end BoseEinstein

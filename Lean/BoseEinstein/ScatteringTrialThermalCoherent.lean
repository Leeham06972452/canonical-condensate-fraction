import BoseEinstein.LocalStateIdentificationHusimi
import BoseEinstein.LocalWeylGaussianAverage
import BoseEinstein.IdealAnnulusPartition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The coherent mixture of one thermal mode

For fugacity `q`, the coherent amplitudes form a centered circular
Gaussian of variance `q / (1 - q)`. Its coherent matrix coefficients
reproduce the geometric Gibbs weights.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

/-- The normalized coherent vector in one oscillator mode. -/
def scatteringModeCoherent (z : ℂ) : OneModeFock :=
  (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) • oneModeExponentialVector z

theorem continuous_scatteringModeCoherent : Continuous scatteringModeCoherent := by
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_norm.pow 2).neg.div_const 2))).smul
    (continuous_weylExponential oneModeExponentialVector inner_oneModeExponentialVector)

theorem norm_scatteringModeCoherent (z : ℂ) : ‖scatteringModeCoherent z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  have h := inner_oneModeExponentialVector z z
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  change (‖oneModeExponentialVector z‖ : ℂ) ^ 2 = Complex.exp ((‖z‖ : ℂ) ^ 2) at h
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_exp] at h
  have hNorm := Complex.ofReal_injective h
  rw [scatteringModeCoherent, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, hNorm, ← Real.exp_nat_mul, ← Real.exp_add]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (-‖z‖ ^ 2 / 2) + ‖z‖ ^ 2 = 0 by ring]
  simp

/-- The Gaussian for a mode of fugacity `q`, obtained from the standard
circular Gaussian by scaling the amplitude. -/
def scatteringModeCoherentLaw (q : ℝ) : Measure ℂ :=
  (numberStateHusimiMeasure 0).map (fun z : ℂ ↦ Real.sqrt (q / (1 - q)) • z)

instance (q : ℝ) : IsProbabilityMeasure (scatteringModeCoherentLaw q) := by
  constructor
  have hScale : Measurable (fun z : ℂ ↦ Real.sqrt (q / (1 - q)) • z) := by fun_prop
  rw [scatteringModeCoherentLaw, Measure.map_apply hScale MeasurableSet.univ]
  simp

private theorem complex_real_finrank : Module.finrank ℝ ℂ = 2 := by simp

private theorem integral_scatteringGaussian_monomial (a : ℝ) (ha : 0 < a) (i j : ℕ) :
    (∫ z : ℂ, z ^ i * conj z ^ j * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) =
      ((Real.sqrt a : ℂ) ^ i * (Real.sqrt a : ℂ) ^ j)⁻¹ *
        (a : ℂ)⁻¹ * (if i = j then (Real.pi * (j.factorial : ℝ) : ℂ) else 0) := by
  let F (z : ℂ) := z ^ i * conj z ^ j * (Real.exp (-‖z‖ ^ 2) : ℂ)
  let r := Real.sqrt a
  let c : ℂ := (r : ℂ) ^ i * (r : ℂ) ^ j
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have hC : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
  have hrSq : r ^ 2 = a := Real.sq_sqrt ha.le
  have h (z : ℂ) : F (r • z) = c * (z ^ i * conj z ^ j *
      (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) := by
    dsimp only [F, c]
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_pow, mul_pow, hrSq, map_mul, Complex.conj_ofReal]
    have he : -(a * ‖z‖ ^ 2) = -a * ‖z‖ ^ 2 := by ring
    rw [he]
    ring
  have hInt := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) F r (hR := hr.le)
  simp only [complex_real_finrank, hrSq, Complex.real_smul, Complex.ofReal_inv] at hInt
  rw [show (∫ z : ℂ, F ((r : ℂ) * z)) = ∫ z : ℂ, c * (z ^ i * conj z ^ j *
      (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) from integral_congr_ae (Eventually.of_forall h),
    integral_const_mul] at hInt
  have hF : (∫ z : ℂ, F z) = _ := integral_husimi_monomial i j
  rw [hF] at hInt
  exact (mul_left_cancel₀ hC) (by
    change c * _ = c * (c⁻¹ * (a : ℂ)⁻¹ * _)
    rw [← mul_assoc c (c⁻¹ * _), ← mul_assoc c c⁻¹, mul_inv_cancel₀ hC, one_mul]
    exact hInt)

theorem scatteringModeCoherent_apply (z : ℂ) (i : ℕ) :
    scatteringModeCoherent z i =
      (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * z ^ i / (Real.sqrt (i.factorial : ℝ) : ℂ) := by
  rw [scatteringModeCoherent, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    oneModeExponentialVector_apply, oneModeExponentialCoefficient, mul_div_assoc]

set_option maxHeartbeats 900000 in
/-- The matrix elements of the thermal coherent mixture are diagonal
with Boltzmann probabilities `(1 - q) q^i`. -/
theorem integral_scatteringModeCoherent_matrix {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (i j : ℕ) :
    (∫ z : ℂ, scatteringModeCoherent z i * conj (scatteringModeCoherent z j)
      ∂scatteringModeCoherentLaw q) =
      if i = j then ((1 - q) * q ^ i : ℝ) else 0 := by
  let g := q / (1 - q)
  let t := Real.sqrt g
  let a := 1 + g
  let r := Real.sqrt a
  let u : ℂ := Real.sqrt (i.factorial : ℝ)
  let v : ℂ := Real.sqrt (j.factorial : ℝ)
  have hg : 0 < g := div_pos hq (sub_pos.2 hq₁)
  have ht : 0 < t := Real.sqrt_pos.2 hg
  have ha : 0 < a := by dsimp only [a]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have htSq : t ^ 2 = g := Real.sq_sqrt hg.le
  have hrSq : r ^ 2 = a := Real.sq_sqrt ha.le
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  let K (z : ℂ) : ℂ := scatteringModeCoherent z i * conj (scatteringModeCoherent z j)
  have hK : Continuous K := by
    have hCoeff (k : ℕ) : Continuous (fun z ↦ scatteringModeCoherent z k) :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k).continuous.comp continuous_scatteringModeCoherent
    exact (hCoeff i).mul (Complex.continuous_conj.comp (hCoeff j))
  have hScale : Measurable (fun z : ℂ ↦ t • z) := by fun_prop
  change (∫ z, K z ∂(numberStateHusimiMeasure 0).map (fun z : ℂ ↦ t • z)) = _
  rw [integral_map hScale.aemeasurable hK.measurable.aestronglyMeasurable,
    numberStateHusimiMeasure, integral_withDensity_eq_integral_toReal_smul
      (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let C : ℂ := ((t : ℂ) ^ i * (t : ℂ) ^ j) / ((Real.pi : ℂ) * u * v)
  have hInt (z : ℂ) :
      (ENNReal.ofReal (numberStateHusimiDensity 0 z)).toReal • K (t • z) =
        C * (z ^ i * conj z ^ j * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) := by
    rw [ENNReal.toReal_ofReal (numberStateHusimiDensity_nonneg _ _)]
    dsimp only [K, C, u, v]
    simp only [scatteringModeCoherent_apply, Complex.real_smul, map_div₀, map_mul,
      map_pow, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
      numberStateHusimiDensity, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      mul_pow, htSq]
    have hExp : (Real.exp (-‖z‖ ^ 2) : ℂ) *
        ((Real.exp (-(g * ‖z‖ ^ 2) / 2) : ℂ) * (Real.exp (-(g * ‖z‖ ^ 2) / 2) : ℂ)) =
        (Real.exp (-a * ‖z‖ ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      dsimp only [a]
      ring
    push_cast at hExp ⊢
    rw [← hExp]
    ring
  rw [integral_congr_ae (Eventually.of_forall hInt), integral_const_mul,
    integral_scatteringGaussian_monomial a ha]
  split_ifs with hij
  · subst j
    have hratio : t ^ 2 / r ^ 2 = q := by
      rw [htSq, hrSq]
      dsimp only [a, g]
      field_simp [(sub_pos.2 hq₁).ne']
      ring
    have hmass : a⁻¹ = 1 - q := by
      dsimp only [a, g]
      field_simp [(sub_pos.2 hq₁).ne']
      ring
    have hC : (t : ℂ) ^ i * (t : ℂ) ^ i / ((r : ℂ) ^ i * (r : ℂ) ^ i) = (q : ℂ) ^ i := by
      rw [← mul_pow, ← mul_pow, ← div_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_div]
      exact congrArg (fun x : ℝ ↦ (x : ℂ) ^ i) (by simpa only [pow_two] using hratio)
    have huSq : u * u = (i.factorial : ℂ) := by
      dsimp only [u]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg i.factorial), Complex.ofReal_natCast]
    have hzPi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    change ((t : ℂ) ^ i * (t : ℂ) ^ i) / ((Real.pi : ℂ) * u * u) *
      (((r : ℂ) ^ i * (r : ℂ) ^ i)⁻¹ * (a : ℂ)⁻¹ *
        (Real.pi * (i.factorial : ℝ) : ℂ)) = _
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← huSq,
      Complex.ofReal_pow, ← Complex.ofReal_inv, hmass]
    calc
      _ = ((t : ℂ) ^ i * (t : ℂ) ^ i / ((r : ℂ) ^ i * (r : ℂ) ^ i)) * ((1 - q : ℝ) : ℂ) := by
        field_simp [hu, hzPi]
      _ = _ := by rw [hC, mul_comm]
  · simp

end
end BoseEinstein

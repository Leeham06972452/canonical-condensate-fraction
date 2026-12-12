import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The quartic moment in the local equilibrium coefficient

The circular noise moments give the exact shifted fourth moment. The
remaining variance is the difference between the expected quartic
energy and the local polynomial in the density.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

/-- The local scattering polynomial (J_b(d)) from the manuscript. -/
def localScatteringPolynomial (b d : ℝ) : ℝ := 2 * d ^ 2 - (d - b) ^ 2

private theorem integral_square_shift_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (a b : ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXX : Integrable (fun x ↦ X x ^ 2) μ) (hXY : Integrable (fun x ↦ X x * Y x) μ)
    (hYY : Integrable (fun x ↦ Y x ^ 2) μ)
    (mX : (∫ x, X x ∂μ) = 0) (mY : (∫ x, Y x ∂μ) = b)
    (mXX : (∫ x, X x ^ 2 ∂μ) = a * b / 2) (mXY : (∫ x, X x * Y x ∂μ) = 0)
    (mYY : (∫ x, Y x ^ 2 ∂μ) = 2 * b ^ 2) :
    (∫ x, (a + 2 * X x + Y x) ^ 2 ∂μ) = a ^ 2 + 4 * a * b + 2 * b ^ 2 := by
  have hExpand (x : Ω) : (a + 2 * X x + Y x) ^ 2 =
      a ^ 2 + (4 * a) * X x + (2 * a) * Y x + 4 * X x ^ 2 + 4 * (X x * Y x) + Y x ^ 2 := by ring
  let i0 : Integrable (fun _ : Ω ↦ a ^ 2) μ := integrable_const _
  let i1 := hX.const_mul (4 * a)
  let i2 := hY.const_mul (2 * a)
  let i3 := hXX.const_mul 4
  let i4 := hXY.const_mul 4
  simp_rw [hExpand]
  have h5' := integral_add ((((i0.add i1).add i2).add i3).add i4) hYY
  have h4' := integral_add (((i0.add i1).add i2).add i3) i4
  have h3' := integral_add ((i0.add i1).add i2) i3
  have h2' := integral_add (i0.add i1) i2
  simp only [Pi.add_apply] at h5' h4' h3' h2'
  rw [h5', h4', h3', h2', integral_add i0 i1]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, mX, mY, mXX, mXY, mYY]
  ring

/-- The shifted complex fourth moment with the moments of circular
Gaussian noise. The hypotheses isolate the noise moments needed by
the local-equilibrium argument. -/
theorem integral_complex_noise_shift_quartic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℂ) (z : ℂ) (b : ℝ)
    (hX : Integrable (fun x ↦ (star z * ξ x).re) μ) (hY : Integrable (fun x ↦ ‖ξ x‖ ^ 2) μ)
    (hXX : Integrable (fun x ↦ (star z * ξ x).re ^ 2) μ)
    (hXY : Integrable (fun x ↦ (star z * ξ x).re * ‖ξ x‖ ^ 2) μ)
    (hYY : Integrable (fun x ↦ ‖ξ x‖ ^ 4) μ)
    (mX : (∫ x, (star z * ξ x).re ∂μ) = 0) (mY : (∫ x, ‖ξ x‖ ^ 2 ∂μ) = b)
    (mXX : (∫ x, (star z * ξ x).re ^ 2 ∂μ) = ‖z‖ ^ 2 * b / 2)
    (mXY : (∫ x, (star z * ξ x).re * ‖ξ x‖ ^ 2 ∂μ) = 0)
    (mYY : (∫ x, ‖ξ x‖ ^ 4 ∂μ) = 2 * b ^ 2) :
    (∫ x, ‖z + ξ x‖ ^ 4 ∂μ) = ‖z‖ ^ 4 + 4 * ‖z‖ ^ 2 * b + 2 * b ^ 2 := by
  let X (x : Ω) := (star z * ξ x).re
  let Y (x : Ω) := ‖ξ x‖ ^ 2
  have hp (u : ℝ) : (u ^ 2) ^ 2 = u ^ 4 := by ring
  have hExpand (x : Ω) : ‖z + ξ x‖ ^ 4 = (‖z‖ ^ 2 + 2 * X x + Y x) ^ 2 := by
    rw [← hp, show ‖z + ξ x‖ ^ 2 = ‖z‖ ^ 2 + 2 * X x + Y x from ?_]
    simp only [X, Y, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hExpand]
  rw [← hp ‖z‖]
  exact integral_square_shift_of_moments μ X Y (‖z‖ ^ 2) b hX hY hXX hXY
    (by simpa only [Y, hp] using hYY) mX mY mXX mXY (by simpa only [Y, hp] using mYY)

private theorem integral_amplitude_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) {m : ℝ}
    (h₂ : Integrable (fun x ↦ ‖Z x‖ ^ 2) μ)
    (h₄ : Integrable (fun x ↦ ‖Z x‖ ^ 4) μ)
    (hMean : (∫ x, ‖Z x‖ ^ 2 ∂μ) = m) :
    Integrable (fun x ↦ (‖Z x‖ ^ 2 - m) ^ 2) μ ∧
      (∫ x, (‖Z x‖ ^ 2 - m) ^ 2 ∂μ) = (∫ x, ‖Z x‖ ^ 4 ∂μ) - m ^ 2 := by
  have hExpand (x : Ω) : (‖Z x‖ ^ 2 - m) ^ 2 = ‖Z x‖ ^ 4 - (2 * m) * ‖Z x‖ ^ 2 + m ^ 2 := by ring
  simp_rw [hExpand]
  have hA := h₂.const_mul (2 * m)
  refine ⟨(h₄.sub hA).add (integrable_const _), ?_⟩
  have hAdd := integral_add (h₄.sub hA) (integrable_const (m ^ 2))
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd, integral_sub h₄ hA, integral_const_mul,
    hMean, integral_const, probReal_univ, one_smul]
  ring

/-- The quartic energy exceeds the local polynomial by the variance
of the squared condensate amplitude. -/
theorem coherentQuartic_eq_localScatteringPolynomial_add_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) {d b : ℝ}
    (h₂ : Integrable (fun x ↦ ‖Z x‖ ^ 2) μ) (h₄ : Integrable (fun x ↦ ‖Z x‖ ^ 4) μ)
    (hMean : (∫ x, ‖Z x‖ ^ 2 ∂μ) = d - b) :
    (∫ x, ‖Z x‖ ^ 4 ∂μ) + 4 * b * (d - b) + 2 * b ^ 2 =
      localScatteringPolynomial b d + ∫ x, (‖Z x‖ ^ 2 - (d - b)) ^ 2 ∂μ := by
  rw [(integral_amplitude_variance μ Z h₂ h₄ hMean).2, localScatteringPolynomial]
  ring

/-- Equality in the local quartic-energy bound determines the modulus
of the condensate amplitude. -/
theorem coherentQuartic_eq_localScatteringPolynomial_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) {d b : ℝ}
    (h₂ : Integrable (fun x ↦ ‖Z x‖ ^ 2) μ) (h₄ : Integrable (fun x ↦ ‖Z x‖ ^ 4) μ)
    (hMean : (∫ x, ‖Z x‖ ^ 2 ∂μ) = d - b) :
    ((∫ x, ‖Z x‖ ^ 4 ∂μ) + 4 * b * (d - b) + 2 * b ^ 2 = localScatteringPolynomial b d) ↔
      ∀ᵐ x ∂μ, ‖Z x‖ ^ 2 = d - b := by
  have hV := (integral_amplitude_variance μ Z h₂ h₄ hMean).1
  rw [coherentQuartic_eq_localScatteringPolynomial_add_variance μ Z h₂ h₄ hMean]
  have hCancel : (localScatteringPolynomial b d + ∫ x, (‖Z x‖ ^ 2 - (d - b)) ^ 2 ∂μ =
      localScatteringPolynomial b d) ↔ (∫ x, (‖Z x‖ ^ 2 - (d - b)) ^ 2 ∂μ) = 0 := by
    constructor <;> intro h <;> linarith only [h]
  rw [hCancel, integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hV]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
  · intro h
    filter_upwards [h] with x hx
    simp only [hx, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply]

end
end BoseEinstein

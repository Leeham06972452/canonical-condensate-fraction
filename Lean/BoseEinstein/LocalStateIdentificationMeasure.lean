import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Determination of a Husimi outcome law by its characteristic function

The phase (2\operatorname{Im}\langle z,a\rangle_\mathbb{C}), with `a`
arbitrary, tests every real direction in the complex space of outcomes.
-/

namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace

/-- The Husimi characteristic function determines any finite outcome law
on a separable complex Hilbert space. -/
theorem measure_eq_of_husimi_characteristic {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ ν : Measure H) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : H,
      (∫ z, Complex.exp (2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I) ∂μ) =
        ∫ z, Complex.exp (2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I) ∂ν) : μ = ν := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  have hIm (c : ℂ) : ((Complex.I / 2) * c).im = c.re / 2 := by
    have hScalar : Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hScalar, Complex.mul_im]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hPhase (z : H) :
      (2 : ℂ) * ((⟪z, (Complex.I / 2) • t⟫_ℂ).im : ℂ) * Complex.I =
        (⟪z, t⟫_ℝ : ℂ) * Complex.I := by
    rw [inner_smul_right, hIm, real_inner_eq_re_inner ℂ]
    change (2 : ℂ) * (((⟪z, t⟫_ℂ).re / 2 : ℝ) : ℂ) * Complex.I =
      ((⟪z, t⟫_ℂ).re : ℂ) * Complex.I
    push_cast
    ring
  simpa only [hPhase] using h ((Complex.I / 2) • t)

end BoseEinstein

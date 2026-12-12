import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Coherent-state Fourier kernel

The Gaussian kernel used for the Husimi characteristic function in Section 4.3
has a closed form for arbitrary coherent bra and ket labels.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem integral_complex_linear_gaussian (a b : ℂ) :
    (∫ z : ℂ, Complex.exp (-(‖z‖ ^ 2 : ℝ) + a * z + b * conj z)) =
      Real.pi * Complex.exp (a * b) := by
  let c : Fin 2 → ℂ := ![a + b, (a - b) * Complex.I]
  let F (x : Fin 2 → ℝ) : ℂ :=
    Complex.exp (-(1 : ℂ) * (∑ i, (x i : ℂ) ^ 2) + ∑ i, c i * x i)
  have hlinear (z : ℂ) :
      a * z + b * conj z = (a + b) * z.re + ((a - b) * Complex.I) * z.im := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hF (z : ℂ) : F (Complex.measurableEquivPi z) =
      Complex.exp (-(‖z‖ ^ 2 : ℝ) + a * z + b * conj z) := by
    simp only [F, c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.measurableEquivPi_apply]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    push_cast
    linear_combination -(hlinear z)
  simp_rw [← hF]
  rw [Complex.volume_preserving_equiv_pi.integral_comp
    Complex.measurableEquivPi.measurableEmbedding F]
  unfold F
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (b := 1) (by simp)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_one, mul_one, Fin.sum_univ_two, c,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  congr 2
  have h : ((a - b) * Complex.I) ^ 2 = -(a - b) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [h]
  ring

/-- The one-mode Husimi Fourier kernel on unnormalized exponential vectors.
The two factors of one half in the exponent are the Gaussian smoothing factor
and the Weyl displacement normalization. -/
theorem integral_husimi_coherent_fourier_kernel (u v α : ℂ) :
    (∫ z : ℂ, Complex.exp (-(‖z‖ ^ 2 : ℝ) + conj u * z + conj z * v) *
      Complex.exp (conj z * α - conj α * z) / Real.pi) =
      Complex.exp (-(‖α‖ ^ 2 : ℝ) / 2) *
        Complex.exp (-(‖α‖ ^ 2 : ℝ) / 2 - conj α * v + conj u * (α + v)) := by
  simp_rw [← Complex.exp_add]
  rw [integral_div]
  have h (z : ℂ) :
      (-(‖z‖ ^ 2 : ℝ) : ℂ) + conj u * z + conj z * v + (conj z * α - conj α * z) =
        -(‖z‖ ^ 2 : ℝ) + (conj u - conj α) * z + (α + v) * conj z := by ring
  simp_rw [h, integral_complex_linear_gaussian]
  have hα : conj α * α = (‖α‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (Real.pi : ℂ) * Complex.exp ((conj u - conj α) * (α + v)) / Real.pi =
    Complex.exp ((conj u - conj α) * (α + v)) by field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]]
  congr 1
  linear_combination -hα

/-- Tensoring the coherent Fourier kernels gives the smoothing factor and the
matrix coefficient for every finite set of modes. -/
theorem integral_husimi_coherent_fourier_kernel_finite {ι : Type*} [Fintype ι]
    (u v α : ι → ℂ) :
    (∫ z : ι → ℂ, ∏ i,
      Complex.exp (-(‖z i‖ ^ 2 : ℝ) + conj (u i) * z i + conj (z i) * v i) *
      Complex.exp (conj (z i) * α i - conj (α i) * z i) / Real.pi) =
      Complex.exp (∑ i, -(‖α i‖ ^ 2 : ℝ) / 2) *
        Complex.exp (∑ i, (-(‖α i‖ ^ 2 : ℝ) / 2 - conj (α i) * v i +
          conj (u i) * (α i + v i))) := by
  rw [integral_fintype_prod_volume_eq_prod (f := fun i z ↦
    Complex.exp (-(‖z‖ ^ 2 : ℝ) + conj (u i) * z + conj z * v i) *
      Complex.exp (conj z * α i - conj (α i) * z) / Real.pi)]
  simp_rw [integral_husimi_coherent_fourier_kernel, Finset.prod_mul_distrib, ← Complex.exp_sum]

end

end BoseEinstein

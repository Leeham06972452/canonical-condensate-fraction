import BoseEinstein.GaussianFourthMoment
import BoseEinstein.CoherentLocalQuartic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-point moments of circular Gaussian noise

The two real coordinates of the complex noise are independent centered
Gaussians with equal variances. Their actual probability law gives the
quartic moment of the displaced field.
-/

namespace BoseEinstein

open ProbabilityTheory MeasureTheory
open scoped NNReal

noncomputable section

private theorem integrable_gaussian_shift_pow (a : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (a + x) ^ n) (gaussianReal 0 v) := by
  have h : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal a v) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x)
      (μ := gaussianReal a v) (by simp) n
  rw [← zero_add a, ← gaussianReal_map_const_add (μ := 0) (v := v) a] at h
  exact h.comp_measurable (by fun_prop)

private theorem centeredGaussian_shift_sq (a : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, (a + x) ^ 2 ∂gaussianReal 0 v) = a ^ 2 + (v : ℝ) := by
  have hExpand (x : ℝ) : (a + x) ^ 2 = a ^ 2 + (2 * a) * x + x ^ 2 := by ring
  have h₁ : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
    simpa only [pow_one] using integrable_centeredGaussian_pow v 1
  have i₀ : Integrable (fun _ : ℝ ↦ a ^ 2) (gaussianReal 0 v) := integrable_const _
  have i₁ := h₁.const_mul (2 * a)
  have i₂ := integrable_centeredGaussian_pow v 2
  have hAdd := integral_add (i₀.add i₁) i₂
  simp only [Pi.add_apply] at hAdd
  simp_rw [hExpand]
  rw [hAdd, integral_add i₀ i₁, integral_const_mul (2 * a) (fun x : ℝ ↦ x)]
  simp only [integral_const, probReal_univ, one_smul, integral_id_gaussianReal,
    mul_zero, add_zero, (centeredGaussian_power_moments v).1]

private theorem centeredGaussian_shift_fourth (a : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, (a + x) ^ 4 ∂gaussianReal 0 v) =
      a ^ 4 + 6 * a ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  have hExpand (x : ℝ) : (a + x) ^ 4 =
      a ^ 4 + (4 * a ^ 3) * x + (6 * a ^ 2) * x ^ 2 + (4 * a) * x ^ 3 + x ^ 4 := by ring
  have h₁ : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
    simpa only [pow_one] using integrable_centeredGaussian_pow v 1
  have i₀ : Integrable (fun _ : ℝ ↦ a ^ 4) (gaussianReal 0 v) := integrable_const _
  have i₁ := h₁.const_mul (4 * a ^ 3)
  have i₂ := (integrable_centeredGaussian_pow v 2).const_mul (6 * a ^ 2)
  have i₃ := (integrable_centeredGaussian_pow v 3).const_mul (4 * a)
  have i₄ := integrable_centeredGaussian_pow v 4
  have hAdd₄ := integral_add (((i₀.add i₁).add i₂).add i₃) i₄
  have hAdd₃ := integral_add ((i₀.add i₁).add i₂) i₃
  have hAdd₂ := integral_add (i₀.add i₁) i₂
  simp only [Pi.add_apply] at hAdd₄ hAdd₃ hAdd₂
  simp_rw [hExpand]
  rw [hAdd₄, hAdd₃, hAdd₂, integral_add i₀ i₁, integral_const_mul (4 * a ^ 3) (fun x : ℝ ↦ x)]
  rcases centeredGaussian_power_moments v with ⟨m₂, m₃, m₄⟩
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
    mul_zero, add_zero, m₂, m₃, m₄]

/-- The law of centered circular complex Gaussian noise with
`E |ξ|² = b`. Its real coordinates have variance `b/2`. -/
def circularGaussian (b : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 (b / 2)).prod (gaussianReal 0 (b / 2))).map Complex.equivRealProdCLM.symm

instance (b : ℝ≥0) : IsProbabilityMeasure (circularGaussian b) :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable).2 inferInstance

private theorem complex_add_coordinate_sq (z : ℂ) (x : ℝ × ℝ) :
    ‖z + Complex.equivRealProdCLM.symm x‖ ^ 2 = (z.re + x.1) ^ 2 + (z.im + x.2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (z.re + x.1) * (z.re + x.1) + (z.im + x.2) * (z.im + x.2) = _
  ring

/-- The second moment of a constant plus circular noise. -/
theorem integral_circularGaussian_shift_sq (b : ℝ≥0) (z : ℂ) :
    (∫ x, ‖z + x‖ ^ 2 ∂circularGaussian b) = ‖z‖ ^ 2 + (b : ℝ) := by
  let v : ℝ≥0 := b / 2
  let μ := gaussianReal 0 v
  rw [circularGaussian, integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
    (by fun_prop)]
  change (∫ x, ‖z + Complex.equivRealProdCLM.symm x‖ ^ 2 ∂μ.prod μ) = _
  simp_rw [complex_add_coordinate_sq]
  rw [integral_add ((integrable_gaussian_shift_pow z.re v 2).comp_fst μ)
    ((integrable_gaussian_shift_pow z.im v 2).comp_snd μ)]
  rw [integral_fun_fst (fun x ↦ (z.re + x) ^ 2), integral_fun_snd (fun x ↦ (z.im + x) ^ 2)]
  simp only [probReal_univ, one_smul, μ, centeredGaussian_shift_sq]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [v, NNReal.coe_div, NNReal.coe_ofNat]
  ring

/-- Integrability and the exact fourth moment of a constant displaced
by centered circular Gaussian noise. -/
theorem circularGaussian_shift_fourth (b : ℝ≥0) (z : ℂ) :
    Integrable (fun x ↦ ‖z + x‖ ^ 4) (circularGaussian b) ∧
      (∫ x, ‖z + x‖ ^ 4 ∂circularGaussian b) =
        ‖z‖ ^ 4 + 4 * (b : ℝ) * ‖z‖ ^ 2 + 2 * (b : ℝ) ^ 2 := by
  let v : ℝ≥0 := b / 2
  let μ := gaussianReal 0 v
  let X (x : ℝ) := (z.re + x) ^ 2
  let Y (x : ℝ) := (z.im + x) ^ 2
  let X₄ (x : ℝ) := (z.re + x) ^ 4
  let Y₄ (x : ℝ) := (z.im + x) ^ 4
  have hExpand (x : ℝ × ℝ) :
      ‖z + Complex.equivRealProdCLM.symm x‖ ^ 4 = X₄ x.1 + 2 * (X x.1 * Y x.2) + Y₄ x.2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, complex_add_coordinate_sq]
    dsimp only [X, Y, X₄, Y₄]
    ring
  have i₁ : Integrable (fun x ↦ X₄ x.1) (μ.prod μ) :=
    (integrable_gaussian_shift_pow z.re v 4).comp_fst μ
  have i₂ : Integrable (fun x ↦ 2 * (X x.1 * Y x.2)) (μ.prod μ) :=
    ((integrable_gaussian_shift_pow z.re v 2).mul_prod
      (integrable_gaussian_shift_pow z.im v 2)).const_mul 2
  have i₃ : Integrable (fun x ↦ Y₄ x.2) (μ.prod μ) :=
    (integrable_gaussian_shift_pow z.im v 4).comp_snd μ
  have hMeas := Complex.equivRealProdCLM.symm.continuous.measurable
  refine ⟨?_, ?_⟩
  · rw [circularGaussian, integrable_map_measure (by fun_prop) hMeas.aemeasurable]
    change Integrable (fun x ↦ ‖z + Complex.equivRealProdCLM.symm x‖ ^ 4) (μ.prod μ)
    simp_rw [hExpand]
    exact (i₁.add i₂).add i₃
  · rw [circularGaussian, integral_map hMeas.aemeasurable (by fun_prop)]
    change (∫ x, ‖z + Complex.equivRealProdCLM.symm x‖ ^ 4 ∂μ.prod μ) = _
    simp_rw [hExpand]
    have hAdd := integral_add (i₁.add i₂) i₃
    simp only [Pi.add_apply] at hAdd
    rw [hAdd, integral_add i₁ i₂, integral_const_mul, integral_prod_mul X Y,
      integral_fun_fst X₄, integral_fun_snd Y₄]
    simp only [probReal_univ, one_smul, X, Y, X₄, Y₄, μ, centeredGaussian_shift_sq,
      centeredGaussian_shift_fourth]
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by rw [← pow_mul], Complex.sq_norm, Complex.normSq_apply]
    simp only [v, NNReal.coe_div, NNReal.coe_ofNat]
    ring

end
end BoseEinstein

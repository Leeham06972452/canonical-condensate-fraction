import BoseEinstein.SparseProbeBridgeBinFactorization

/-! A Gaussian density comparison uniform over the exact bridge-bin
regression shift. -/

namespace BoseEinstein

open ProbabilityTheory
open scoped NNReal

noncomputable section

private theorem sparseProbe_square_shift_le (x y : ℝ) : x ^ 2 / 2 - y ^ 2 ≤ (x - y) ^ 2 := by
  nlinarith only [sq_nonneg (x - 2 * y)]

/-- Uniformly bound a shifted Gaussian by broadening the reference
variance and paying the squared displacement in the prefactor. -/
theorem sparseProbe_gaussianPDFReal_shift_broaden {v : ℝ≥0} (hv : 0 < v) (x μ μ₀ : ℝ) :
    gaussianPDFReal μ v x ≤
      (Real.sqrt 2 * Real.exp ((μ - μ₀) ^ 2 / (2 * v))) * gaussianPDFReal μ₀ (2 * v) x := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hSq := sparseProbe_square_shift_le (x - μ₀) (μ - μ₀)
  have hExp : -(x - μ) ^ 2 / (2 * (v : ℝ)) ≤
      (μ - μ₀) ^ 2 / (2 * (v : ℝ)) + -(x - μ₀) ^ 2 / (2 * (2 * (v : ℝ))) := by
    have h := div_le_div_of_nonneg_right hSq (show 0 ≤ 2 * (v : ℝ) by positivity)
    rw [sub_div, div_div] at h
    have hId : x - μ₀ - (μ - μ₀) = x - μ := by ring
    rw [hId] at h
    rw [neg_div, neg_div, show 2 * (2 * (v : ℝ)) = 2 * (2 * (v : ℝ)) by rfl]
    linarith only [h]
  have hS : Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  simp only [gaussianPDFReal_def, NNReal.coe_mul, NNReal.coe_ofNat, hS]
  rw [mul_inv_rev]
  have h₂ : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp
      ((μ - μ₀) ^ 2 / (2 * (v : ℝ)) + -(x - μ₀) ^ 2 / (2 * (2 * (v : ℝ)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by rw [Real.exp_add]; field_simp

private theorem sparseProbe_gaussianPDFReal_broaden_leave_decay {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal 0 v x =
      (Real.sqrt 2 * Real.exp (-x ^ 2 / (4 * v))) * gaussianPDFReal 0 (2 * v) x := by
  have hS : Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  have h₂ : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hExp : -x ^ 2 / (2 * (v : ℝ)) =
      -x ^ 2 / (4 * (v : ℝ)) + -x ^ 2 / (2 * (2 * (v : ℝ))) := by
    have hv' : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
    field_simp
    ring
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat, hS, hExp, Real.exp_add, mul_inv_rev]
  field_simp

/-- A scalar proposal bin can use a fixed Gaussian starting center.
The shift that depends on the realized bin increment is absorbed by
broadening the free-increment Gaussian. -/
theorem sparseProbe_gaussianPDFReal_regression_broaden {v d : ℝ≥0} (hv : 0 < v) (hd : 0 < d)
    (m m₀ c a x z : ℝ) (hSmall : c ^ 2 * (8 * (d : ℝ)) ≤ (v : ℝ)) :
    gaussianPDFReal (m - c * (z - a)) v x * gaussianPDFReal a d z ≤
      (2 * Real.sqrt 2 * Real.exp ((m - m₀ + c * a) ^ 2 / v + a ^ 2 / (2 * d))) *
        (gaussianPDFReal m₀ (2 * v) x * gaussianPDFReal 0 (4 * d) z) := by
  have hd' : 0 < (d : ℝ) := NNReal.coe_pos.mpr hd
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hD := sparseProbe_gaussianPDFReal_shift_broaden hd z a 0
  rw [sub_zero, sparseProbe_gaussianPDFReal_broaden_leave_decay (by positivity : 0 < 2 * d),
    show 2 * (2 * d) = 4 * d by ring] at hD
  simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hD
  have hV := sparseProbe_gaussianPDFReal_shift_broaden hv x (m - c * (z - a)) m₀
  have hShift : (m - c * (z - a) - m₀) ^ 2 ≤ 2 * (m - m₀ + c * a) ^ 2 + 2 * (c * z) ^ 2 := by
    nlinarith only [sq_nonneg (m - m₀ + c * a + c * z)]
  have hRatio : c ^ 2 / (v : ℝ) ≤ 1 / (8 * (d : ℝ)) :=
    (div_le_div_iff₀ hv' (by positivity)).mpr (by simpa only [one_mul] using hSmall)
  have hR : (c * z) ^ 2 / (v : ℝ) ≤ z ^ 2 / (8 * (d : ℝ)) := by
    rw [mul_pow, mul_comm (c ^ 2), mul_div_assoc, div_eq_mul_inv (z ^ 2), ← one_div]
    exact mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)
  have hE : (m - c * (z - a) - m₀) ^ 2 / (2 * (v : ℝ)) +
      a ^ 2 / (2 * (d : ℝ)) + -z ^ 2 / (4 * (2 * (d : ℝ))) ≤
      (m - m₀ + c * a) ^ 2 / (v : ℝ) + a ^ 2 / (2 * (d : ℝ)) := by
    have h := div_le_div_of_nonneg_right hShift (show 0 ≤ 2 * (v : ℝ) by positivity)
    rw [add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    rw [neg_div, show 4 * (2 * (d : ℝ)) = 8 * (d : ℝ) by ring]
    linarith only [h, hR]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hProd := mul_le_mul hV hD (gaussianPDFReal_nonneg _ _ _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (gaussianPDFReal_nonneg _ _ _))
  refine hProd.trans ?_
  have hRewrite :
      ((Real.sqrt 2 * Real.exp ((m - c * (z - a) - m₀) ^ 2 / (2 * (v : ℝ)))) *
          gaussianPDFReal m₀ (2 * v) x) *
        ((Real.sqrt 2 * Real.exp (a ^ 2 / (2 * (d : ℝ)))) *
          ((Real.sqrt 2 * Real.exp (-z ^ 2 / (4 * (2 * (d : ℝ))))) * gaussianPDFReal 0 (4 * d) z)) =
        (2 * Real.sqrt 2 * Real.exp ((m - c * (z - a) - m₀) ^ 2 / (2 * (v : ℝ)) +
          a ^ 2 / (2 * (d : ℝ)) + -z ^ 2 / (4 * (2 * (d : ℝ))))) *
          (gaussianPDFReal m₀ (2 * v) x * gaussianPDFReal 0 (4 * d) z) := by
    rw [Real.exp_add, Real.exp_add]
    let F := Real.exp ((m - c * (z - a) - m₀) ^ 2 / (2 * (v : ℝ)))
    let G := Real.exp (a ^ 2 / (2 * (d : ℝ)))
    let K := Real.exp (-z ^ 2 / (4 * (2 * (d : ℝ))))
    let U := gaussianPDFReal m₀ (2 * v) x
    let V := gaussianPDFReal 0 (4 * d) z
    change (Real.sqrt 2 * F * U) * (Real.sqrt 2 * G * (Real.sqrt 2 * K * V)) =
      2 * Real.sqrt 2 * (F * G * K) * (U * V)
    calc
      _ = (Real.sqrt 2) ^ 2 * Real.sqrt 2 * (F * G * K) * (U * V) := by ring
      _ = _ := by rw [h2]
  rw [hRewrite]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity))
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))

end
end BoseEinstein

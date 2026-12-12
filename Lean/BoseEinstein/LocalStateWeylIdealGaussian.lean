import BoseEinstein.LocalStateWeylThermalReference
import BoseEinstein.LocalStateWeylConditionalReplacement
import BoseEinstein.LocalStateIdentificationMeasure
import BoseEinstein.RescaledIdealThermalBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The independent ideal Husimi product as a finite real Gaussian image
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {J : Type*} [Fintype J]

local instance : InnerProductSpace ℝ (EuclideanSpace ℂ J) := InnerProductSpace.rclikeToReal ℂ _

/-- Scale each complex coordinate by a real standard-deviation factor. -/
def modeGaussianDilation (s : J → ℝ) : EuclideanSpace ℂ J →L[ℝ] EuclideanSpace ℂ J :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun j ↦ s j • x j)
    map_add' x y := by ext j; exact smul_add (s j) (x j) (y j)
    map_smul' c x := by ext j; exact smul_comm (s j) c (x j) }

@[simp] theorem modeGaussianDilation_apply (s : J → ℝ) (x : EuclideanSpace ℂ J) (j : J) :
    modeGaussianDilation s x j = s j • x j := rfl

theorem norm_modeGaussianDilation_le (s : J → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ j, |s j| ≤ C) : ‖modeGaussianDilation s‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change ‖(modeGaussianDilation s x) j‖ ^ 2 ≤ C ^ 2 * ‖x j‖ ^ 2
  rw [modeGaussianDilation_apply, norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hs j) 2) (sq_nonneg _)

private theorem modeGaussianDilation_real_inner (s : J → ℝ) (x y : EuclideanSpace ℂ J) :
    ⟪modeGaussianDilation s x, y⟫_ℝ = ⟪x, modeGaussianDilation s y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  change (⟪modeGaussianDilation s x, y⟫_ℂ).re = (⟪x, modeGaussianDilation s y⟫_ℂ).re
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (⟪modeGaussianDilation s x j, y j⟫_ℂ).re = (⟪x j, modeGaussianDilation s y j⟫_ℂ).re
  rw [modeGaussianDilation_apply, modeGaussianDilation_apply, Complex.real_smul, Complex.real_smul]
  change (⟪(s j : ℂ) • x j, y j⟫_ℂ).re = (⟪x j, (s j : ℂ) • y j⟫_ℂ).re
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- In real coordinates, a complex Husimi outcome with geometric parameter
`p` has standard deviation `(2p)⁻¹/²` in each coordinate. -/
def geometricHusimiScale (p : unitInterval) : ℝ := (Real.sqrt (2 * (p : ℝ)))⁻¹

theorem geometricHusimiScale_sq {p : unitInterval} :
    geometricHusimiScale p ^ 2 = (2 * (p : ℝ))⁻¹ := by
  rw [geometricHusimiScale, inv_pow, Real.sq_sqrt (mul_nonneg (by norm_num) p.property.1)]

/-- Diagonal covariance square root for the physical ideal upper modes. -/
def upperIdealHusimiDilation (L : SideLength) (β m r R : ℝ) (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    EuclideanSpace ℂ (thermalAnnulusModes L r R) →L[ℝ] EuclideanSpace ℂ (thermalAnnulusModes L r R) :=
  modeGaussianDilation (fun k : thermalAnnulusModes L r R ↦ geometricHusimiScale
    (idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ hm k)))

private def husimiRealDirection (a : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  (2 : ℝ) • ((-Complex.I) • a)

private theorem husimiPhase_real_inner (z a : EuclideanSpace ℂ J) :
    2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I = (⟪z, husimiRealDirection a⟫_ℝ : ℂ) * Complex.I := by
  rw [husimiRealDirection, real_inner_smul_right, real_inner_eq_re_inner ℂ, inner_smul_right]
  change _ = ((2 * ((-Complex.I) * ⟪z, a⟫_ℂ).re : ℝ) : ℂ) * Complex.I
  rw [Complex.mul_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
    zero_mul, neg_one_mul, zero_sub, neg_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The actual product of geometric Husimi laws is the coordinatewise
dilation of the standard Gaussian on the Euclidean outcome space. -/
theorem geometricHusimiProduct_eq_map_stdGaussian (p : J → unitInterval) (hp : ∀ j, p j ≠ 0) :
    (Measure.pi (fun j ↦ diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n}))).map
      (MeasurableEquiv.toLp 2 (J → ℂ)) =
      (stdGaussian (EuclideanSpace ℂ J)).map (modeGaussianDilation (fun j ↦ geometricHusimiScale (p j))) := by
  let μ (j : J) := diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n})
  let e := MeasurableEquiv.toLp 2 (J → ℂ)
  let D := modeGaussianDilation (fun j ↦ geometricHusimiScale (p j))
  let (j : J) : IsProbabilityMeasure (μ j) := isProbabilityMeasure_geometricHusimi (hp j)
  let : IsProbabilityMeasure ((Measure.pi μ).map e) := ⟨by
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℂ J)).map D) := ⟨by
    rw [Measure.map_apply D.continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  change (Measure.pi μ).map e = (stdGaussian (EuclideanSpace ℂ J)).map D
  apply measure_eq_of_husimi_characteristic _ _
  intro a
  have hRaw : (∫ z, Complex.exp (2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I) ∂(Measure.pi μ).map e) =
      (Real.exp (-(∑ j, ‖a j‖ ^ 2 / (p j : ℝ))) : ℂ) := by
    rw [integral_map_equiv e]
    have heq (z : J → ℂ) : 2 * ((⟪e z, a⟫_ℂ).im : ℂ) * Complex.I =
        ∑ j, 2 * ((conj (z j) * a j).im : ℂ) * Complex.I := by
      rw [PiLp.inner_apply, Complex.im_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply']
      rfl
    simp_rw [heq]
    exact integral_geometricHusimi_characteristic_pi p hp a
  have hN : ‖D (husimiRealDirection a)‖ ^ 2 = 2 * ∑ j, ‖a j‖ ^ 2 / (p j : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpj : (p j : ℝ) ≠ 0 := fun h ↦ hp j (Subtype.ext h)
    change ‖D (husimiRealDirection a) j‖ ^ 2 = _
    simp only [D, modeGaussianDilation_apply, husimiRealDirection, PiLp.smul_apply, norm_smul,
      Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_pow, sq_abs, geometricHusimiScale_sq]
    field_simp [hpj]
  rw [hRaw]
  simp_rw [husimiPhase_real_inner]
  rw [integral_map D.continuous.measurable.aemeasurable (by fun_prop)]
  change _ = ∫ x, Complex.exp ((⟪D x, husimiRealDirection a⟫_ℝ : ℂ) * Complex.I)
    ∂stdGaussian (EuclideanSpace ℂ J)
  have hSym (x : EuclideanSpace ℂ J) :
      ⟪D x, husimiRealDirection a⟫_ℝ = ⟪x, D (husimiRealDirection a)⟫_ℝ :=
    modeGaussianDilation_real_inner (fun j ↦ geometricHusimiScale (p j)) x (husimiRealDirection a)
  simp_rw [hSym]
  rw [← charFun_apply, charFun_stdGaussian, Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_pow, hN]
  push_cast
  ring

/-- The ideal physical upper modes have the Gaussian diagonal representation
required by the conditional concentration estimate. -/
theorem upperIdealHusimi_eq_map_stdGaussian (L : SideLength) {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    (upperIdealHusimi L β m r R hβ.le hm).map
      (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)) =
      (stdGaussian (EuclideanSpace ℂ (thermalAnnulusModes L r R))).map
        (upperIdealHusimiDilation L β m r R hβ.le hm) := by
  apply geometricHusimiProduct_eq_map_stdGaussian
  intro k
  have hk := ((mem_thermalAnnulusModes _ _ _ _).1 k.property).1
  exact idealGeometricSuccess_ne_zero (mul_pos hβ (add_pos_of_pos_of_nonneg
    (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos (hr.trans_lt hk))) hm))

/-- The standard deviations of the physical reference obey the uniform
upper-mode gap bound. -/
theorem norm_upperIdealHusimiDilation_le (L : SideLength) {β₀ β m r R : ℝ}
    (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 < r) :
    ‖upperIdealHusimiDilation L β m r R (h₀.le.trans hβ) hm‖ ≤
      Real.sqrt ((1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / 2) := by
  let g := β₀ * (rescaledKineticCoefficient * r ^ 2)
  have hg : 0 < g := mul_pos h₀ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))
  have hC : 0 ≤ (1 + g⁻¹) / 2 := by positivity
  unfold upperIdealHusimiDilation
  refine norm_modeGaussianDilation_le _ (Real.sqrt_nonneg _) (fun k ↦ ?_)
  let p := idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L (h₀.le.trans hβ) hm k)
  have hk := ((mem_thermalAnnulusModes _ _ _ _).1 k.property).1
  have hgap : g ≤ idealModeGap L β m k := idealModeGap_lower L h₀.le hβ hm hr.le hk.le
  have hB := (boseOccupation_le_inv_gap (hg.trans_le hgap)).trans (inv_anti₀ hg hgap)
  have hp : (p : ℝ)⁻¹ = 1 + boseOccupation (idealModeGap L β m k) :=
    inverse_idealGeometricSuccess (hg.trans_le hgap)
  change |geometricHusimiScale p| ≤ Real.sqrt ((1 + g⁻¹) / 2)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, geometricHusimiScale_sq, Real.sq_sqrt hC, mul_inv, mul_comm, hp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (add_le_add_right hB _) (by norm_num)

/-- Replace the conditional upper modes by the actual ideal Husimi law,
with the physical covariance and probe constants already substituted. -/
theorem norm_integral_sub_le_physicalWeyl_idealHusimi {I : Type*} [Fintype I]
    (L : SideLength) {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 < r)
    (lo : I → Mode) (f : Position → ℂ)
    (μ ν : Measure (EuclideanSpace ℂ I)) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel (EuclideanSpace ℂ I) (EuclideanSpace ℂ (thermalAnnulusModes L r R))) [IsMarkovKernel κ]
    (hKL : klDiv (μ ⊗ₘ κ) (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
      (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)))) ≠ ⊤) :
    ‖(∫ z, physicalWeylSpatialAverage L r R lo f z ∂(μ ⊗ₘ κ)) -
      (∫ z, physicalWeylSpatialAverage L r R lo f z ∂(μ.prod
        ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
          (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)))))‖ ≤
      4 * Real.sqrt (Real.pi ^ 2 * (2 * ((1 + ∫ x, ‖f x‖) / Real.sqrt (L.val ^ 3)) *
        Real.sqrt ((1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / 2)) ^ 2 / 8 *
        (klDiv (μ ⊗ₘ κ) (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
          (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ))))).toReal) := by
  have hβ' := h₀.trans_le hβ
  rw [upperIdealHusimi_eq_map_stdGaussian L hβ' hm hr.le] at hKL ⊢
  have hs : 0 < Real.sqrt ((1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / 2) := by
    have hg : 0 < β₀ * (rescaledKineticCoefficient * r ^ 2) :=
      mul_pos h₀ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))
    exact Real.sqrt_pos.mpr (by positivity)
  exact norm_integral_sub_le_physicalWeyl_gaussian L r R lo f μ ν κ
    (upperIdealHusimiDilation L β m r R hβ'.le hm) hs
    (norm_upperIdealHusimiDilation_le L h₀ hβ hm hr) hKL

end
end BoseEinstein

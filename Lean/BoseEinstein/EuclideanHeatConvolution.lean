import BoseEinstein.TorusGaussian
import BoseEinstein.ProductDensities

/-!
# Convolution of the Euclidean heat kernel

Completing the square gives the Gaussian convolution at every endpoint.
The product over the three directions is the displacement density of
one particle in physical units.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

/-- The scalar Euclidean heat density, with displacement variance \(2t\). -/
def euclideanHeatDensity (t x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t))

theorem euclideanHeatDensity_nonneg (t x : ℝ) : 0 ≤ euclideanHeatDensity t x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

theorem gaussianPDFReal_eq_euclideanHeatDensity {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    gaussianPDFReal 0 (2 * t).toNNReal x = euclideanHeatDensity t x := by
  rw [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (mul_nonneg (by norm_num) ht)]
  unfold euclideanHeatDensity
  rw [show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring, show 2 * (2 * t) = 4 * t by ring]

private theorem gaussianConvolution_constant {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.sqrt (Real.pi / ((s + t) / (4 * s * t))) =
        (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ := by
  have hst : 0 < s + t := add_pos hs ht
  let A := (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.sqrt (Real.pi / ((s + t) / (4 * s * t)))
  let B := (Real.sqrt (4 * Real.pi * (s + t)))⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ha : 0 ≤ Real.pi / ((s + t) / (4 * s * t)) := by positivity
  have h : A ^ 2 = B ^ 2 := by
    dsimp only [A, B]
    simp only [mul_pow, inv_pow, Real.sq_sqrt (show 0 ≤ 4 * Real.pi * s by positivity),
      Real.sq_sqrt (show 0 ≤ 4 * Real.pi * t by positivity),
      Real.sq_sqrt ha, Real.sq_sqrt (show 0 ≤ 4 * Real.pi * (s + t) by positivity)]
    field_simp [hs.ne', ht.ne', hst.ne', Real.pi_ne_zero]
  exact (Real.sqrt_sq hA).symm.trans ((congrArg Real.sqrt h).trans (Real.sqrt_sq hB))

theorem lintegral_gaussianPDF_heat_convolution {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, gaussianPDF 0 (2 * s).toNNReal y * gaussianPDF 0 (2 * t).toNNReal (x - y)) =
      gaussianPDF 0 (2 * (s + t)).toNNReal x := by
  let a := (s + t) / (4 * s * t)
  let c := s * x / (s + t)
  let C := (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.exp (-x ^ 2 / (4 * (s + t)))
  have hst : 0 < s + t := add_pos hs ht
  have ha : 0 < a := by dsimp only [a]; positivity
  have hsq (y : ℝ) : -y ^ 2 / (4 * s) + -(x - y) ^ 2 / (4 * t) =
      -a * (y - c) ^ 2 + -x ^ 2 / (4 * (s + t)) := by
    dsimp only [a, c]
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  have hF (y : ℝ) : euclideanHeatDensity s y * euclideanHeatDensity t (x - y) =
      C * Real.exp (-a * (y - c) ^ 2) := by
    simp only [euclideanHeatDensity, C, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add]
    rw [hsq, Real.exp_add]
    ring
  let g (y : ℝ) := Real.exp (-a * y ^ 2)
  have hG : Integrable g := integrable_exp_neg_mul_sq ha
  have hP : MeasurePreserving (fun y : ℝ ↦ y - c) volume volume :=
    ⟨measurable_id.sub measurable_const, by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-c)⟩
  have hInt : Integrable (fun y ↦ euclideanHeatDensity s y * euclideanHeatDensity t (x - y)) := by
    simp_rw [hF]
    exact (hP.integrable_comp_of_integrable hG).const_mul _
  have hIntegral : (∫ y, g (y - c)) = Real.sqrt (Real.pi / a) := by
    calc
      _ = ∫ y, g y ∂(volume : Measure ℝ).map (fun y ↦ y - c) :=
        (integral_map hP.measurable.aemeasurable
          (by rw [hP.map_eq]; exact hG.aestronglyMeasurable)).symm
      _ = _ := by rw [hP.map_eq]; exact integral_gaussian a
  have hn (y : ℝ) : 0 ≤ euclideanHeatDensity s y * euclideanHeatDensity t (x - y) :=
    mul_nonneg (euclideanHeatDensity_nonneg _ _) (euclideanHeatDensity_nonneg _ _)
  change (∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 (2 * s).toNNReal y) *
    ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (x - y))) =
      ENNReal.ofReal (gaussianPDFReal 0 (2 * (s + t)).toNNReal x)
  simp_rw [gaussianPDFReal_eq_euclideanHeatDensity hs.le,
    gaussianPDFReal_eq_euclideanHeatDensity ht.le, gaussianPDFReal_eq_euclideanHeatDensity hst.le,
    ← ENNReal.ofReal_mul (euclideanHeatDensity_nonneg _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hn)]
  congr 1
  simp_rw [hF]
  rw [integral_const_mul]
  change C * (∫ y, g (y - c)) = _
  rw [hIntegral]
  calc
    _ = ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.sqrt (Real.pi / a)) * Real.exp (-x ^ 2 / (4 * (s + t))) := by dsimp only [C]; ring
    _ = _ := by rw [gaussianConvolution_constant hs ht]; rfl

end
end BoseEinstein

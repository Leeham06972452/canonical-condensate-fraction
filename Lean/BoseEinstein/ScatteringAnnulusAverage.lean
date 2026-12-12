import BoseEinstein.ComplexRadialScatteringBall
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the local scattering inequality over a spherical shell

A probability law on scattering radii and the normalized sphere law
turn the radial energy estimate into a lower bound by the squared
averaged wave.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

/-- Uniform probability on the unit sphere in position space. -/
def positionSphereProbability : Measure (sphere (0 : Position) 1) :=
  (positionSphereMeasure univ)⁻¹ • positionSphereMeasure

instance : IsProbabilityMeasure positionSphereProbability := by
  have hn : positionSphereMeasure univ ≠ 0 := by
    intro h
    have hp := positionSphereMeasure_real_univ
    rw [Measure.real, h, ENNReal.toReal_zero] at hp
    exact (mul_pos (by norm_num) Real.pi_pos).ne' hp.symm
  refine ⟨?_⟩
  rw [positionSphereProbability, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

theorem integral_positionSphereProbability (F : sphere (0 : Position) 1 → ℝ) :
    (∫ s, F s ∂positionSphereProbability) = (∫ s, F s ∂positionSphereMeasure) / (4 * Real.pi) := by
  rw [positionSphereProbability, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← Measure.real, positionSphereMeasure_real_univ, div_eq_mul_inv, mul_comm]

private theorem sq_norm_integral_le_integral_sq_norm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℂ}
    (hF : Integrable F μ) (hSq : Integrable (fun x ↦ ‖F x‖ ^ 2) μ) :
    ‖∫ x, F x ∂μ‖ ^ 2 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have hConv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm F) 2).trans
    (hConv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
      (Eventually.of_forall fun x ↦ norm_nonneg (F x)) hF.norm hSq)

/-- A normalized radial scattering profile with scattering length `a`
at outer radius `r`. -/
def HasNormalizedScatteringProfile (V : ℝ → ℝ) (a r : ℝ) : Prop :=
  ∃ f J : ℝ → ℝ,
    AbsolutelyContinuousOnInterval f 0 r ∧ AbsolutelyContinuousOnInterval J 0 r ∧
    (∀ᵐ s : ℝ, s ∈ uIoc 0 r → J s = rescaledKineticCoefficient * s ^ 2 * deriv f s) ∧
    (∀ᵐ s : ℝ, s ∈ uIoc 0 r → deriv J s = (V s * s ^ 2 / 2) * f s) ∧
    f r = 1 ∧ J 0 = 0 ∧ J r = rescaledKineticCoefficient * (a / (1 - a / r))
/-- The energy in the outer ball bounds the squared shell average.
Every radius carrying weight must exceed the scattering length. -/
theorem scatteringComplexPositionEnergy_ball_ge_averaged {V : ℝ → ℝ} {w : Position → ℂ}
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R C : ℝ}
    (ha : 0 ≤ a) (hV : ∀ r, 0 ≤ V r) (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C)
    (hw : ContDiff ℝ 1 w) (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R)
    (hProfile : ∀ r, a < r → r ≤ R → HasNormalizedScatteringProfile V a r)
    (hInt : Integrable (fun p : ℝ × sphere (0 : Position) 1 ↦ w (p.1 • (p.2 : Position)))
      (μr.prod positionSphereProbability))
    (hIntSq : Integrable (fun p : ℝ × sphere (0 : Position) 1 ↦ ‖w (p.1 • (p.2 : Position))‖ ^ 2)
      (μr.prod positionSphereProbability)) :
    a * ‖∫ p : ℝ × sphere (0 : Position) 1, w (p.1 • (p.2 : Position)) ∂μr.prod positionSphereProbability‖ ^ 2 ≤
      ∫ x in ball (0 : Position) R, scatteringComplexPositionEnergyDensity V w x := by
  let E := scatteringComplexPositionEnergyDensity V w
  let I := ∫ x in ball (0 : Position) R, E x
  let G (p : ℝ × sphere (0 : Position) 1) := ‖w (p.1 • (p.2 : Position))‖ ^ 2
  have hIntE : IntegrableOn E (ball (0 : Position) R) volume :=
    integrableOn_scatteringComplexPositionEnergyDensity hMeas hBound hw
  have hPoint : ∀ᵐ r ∂μr, a * (∫ s, G (r, s) ∂positionSphereProbability) ≤ I := by
    filter_upwards [hSupp] with r hr
    rcases hProfile r hr.1 hr.2 with ⟨f, J, hf, hJ, hFlux, hODE, hEnd, hOrigin, hCoeff⟩
    have hr₀ : 0 < r := ha.trans_lt hr.1
    have hBall := scatteringComplexPositionEnergy_ball_ge_surface hr₀.le hV hMeas hBound hw
      hf hJ hFlux hODE hEnd hOrigin hCoeff
    have hDen : 0 < 1 - a / r := sub_pos.2 ((div_lt_one hr₀).2 hr.1)
    have hA : a ≤ a / (1 - a / r) := by
      apply (le_div_iff₀ hDen).2
      calc
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg ha hr₀.le)) ha
        _ = a := mul_one _
    have hM : (∫ x in ball (0 : Position) r, E x) ≤ I :=
      setIntegral_mono_set hIntE
        (Eventually.of_forall (scatteringComplexPositionEnergyDensity_nonneg hV w))
        (Eventually.of_forall fun _ hx ↦ ball_subset_ball hr.2 hx)
    rw [integral_positionSphereProbability]
    exact ((mul_le_mul_of_nonneg_right hA
      (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))).trans hBall).trans hM
  have h := integral_mono_ae (hIntSq.integral_prod_left.const_mul a) (integrable_const I) hPoint
  rw [integral_const_mul, integral_const, probReal_univ, one_smul, ← integral_prod _ hIntSq] at h
  exact (mul_le_mul_of_nonneg_left (sq_norm_integral_le_integral_sq_norm hInt hIntSq) ha).trans h

end
end BoseEinstein

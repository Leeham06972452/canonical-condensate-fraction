import BoseEinstein.RadialScatteringBall
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Scattering on a ball for complex waves

For bounded measurable radial potentials and continuously differentiable
complex waves, the full Cartesian kinetic energy bounds the spherical
mean of the squared wave at the normalized scattering coefficient.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

theorem integrableOn_bounded_mul_of_isCompact {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} (hs : IsCompact s) {V g : X → ℝ} {C : ℝ}
    (hV : Measurable V) (hC : ∀ x, ‖V x‖ ≤ C) (hg : Continuous g) :
    IntegrableOn (fun x ↦ V x * g x) s μ := by
  have h : IntegrableOn (fun x ↦ C * ‖g x‖) s μ :=
    (continuous_const.mul hg.norm).continuousOn.integrableOn_compact hs
  refine h.mono' (hV.mul hg.measurable).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem intervalIntegrable_bounded_mul {V g : ℝ → ℝ} {C a b : ℝ}
    (hV : Measurable V) (hC : ∀ x, ‖V x‖ ≤ C) (hg : Continuous g) :
    IntervalIntegrable (fun x ↦ V x * g x) volume a b :=
  intervalIntegrable_iff.2
    ((integrableOn_bounded_mul_of_isCompact isCompact_uIcc hV hC hg).mono_set uIoc_subset_uIcc)

private theorem integrableOn_scatteringPositionEnergyDensity {V : ℝ → ℝ} {w : Position → ℝ}
    {C R : ℝ} (hV : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C) (hw : ContDiff ℝ 1 w) :
    IntegrableOn (scatteringPositionEnergyDensity V w) (ball (0 : Position) R) volume := by
  have hK : Continuous (fun x ↦ rescaledKineticCoefficient * ‖fderiv ℝ w x‖ ^ 2) :=
    continuous_const.mul ((hw.continuous_fderiv (by simp)).norm.pow 2)
  have hP := integrableOn_bounded_mul_of_isCompact (μ := volume) (isCompact_closedBall (0 : Position) R)
    (hV.comp continuous_norm.measurable) (fun x ↦ hBound ‖x‖) ((hw.continuous.pow 2).div_const 2)
  have hI := (hK.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : Position) R)).add hP
  refine (hI.mono_set ball_subset_closedBall).congr (Eventually.of_forall fun x ↦ ?_)
  change rescaledKineticCoefficient * ‖fderiv ℝ w x‖ ^ 2 + V ‖x‖ * (w x ^ 2 / 2) = _
  unfold scatteringPositionEnergyDensity
  ring

private theorem scatteringPositionEnergy_ball_ge_surface_of_bounded {V f J : ℝ → ℝ}
    {w : Position → ℝ} {a R C : ℝ} (hR : 0 ≤ R) (hV : ∀ r, 0 ≤ V r)
    (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C) (hw : ContDiff ℝ 1 w)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hJ : AbsolutelyContinuousOnInterval J 0 R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → J r = rescaledKineticCoefficient * r ^ 2 * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → deriv J r = (V r * r ^ 2 / 2) * f r)
    (hBoundary : f R = 1) (hOrigin : J 0 = 0)
    (hEnd : J R = rescaledKineticCoefficient * (a / (1 - a / R))) :
    (a / (1 - a / R)) * ((∫ s : sphere (0 : Position) 1, w (R • (s : Position)) ^ 2 ∂positionSphereMeasure) /
      (4 * Real.pi)) ≤ ∫ x in ball (0 : Position) R, scatteringPositionEnergyDensity V w x := by
  apply scatteringPositionEnergy_ball_ge_surface hR hV hw hf hJ hFlux hODE hBoundary
    hOrigin hEnd (integrableOn_scatteringPositionEnergyDensity hMeas hBound hw)
  · intro s
    let F (r : ℝ) := w (r • (s : Position))
    have hF : ContDiff ℝ 1 F := hw.comp (contDiff_smul_const (s : Position))
    have hK : Continuous (fun r : ℝ ↦ (rescaledKineticCoefficient * r ^ 2) * deriv F r ^ 2) :=
      (continuous_const.mul (continuous_id.pow 2)).mul ((hF.continuous_deriv (by simp)).pow 2)
    have hP := intervalIntegrable_bounded_mul (a := 0) (b := R) hMeas hBound
      (((continuous_id.pow 2).mul (hF.continuous.pow 2)).div_const 2)
    refine ((hK.intervalIntegrable _ _).add hP).congr (fun r _ ↦ ?_)
    change (rescaledKineticCoefficient * r ^ 2) * deriv F r ^ 2 + V r * (r ^ 2 * F r ^ 2 / 2) =
      (rescaledKineticCoefficient * r ^ 2) * deriv F r ^ 2 + (V r * r ^ 2 / 2) * F r ^ 2
    ring
  · intro s
    let A (r : ℝ) := r • (s : Position)
    have hA : Continuous A := continuous_id.smul continuous_const
    have hK : Continuous (fun r : ℝ ↦ r ^ 2 * (rescaledKineticCoefficient * ‖fderiv ℝ w (A r)‖ ^ 2)) :=
      (continuous_id.pow 2).mul (continuous_const.mul
        (((hw.continuous_fderiv (by simp)).comp hA).norm.pow 2))
    have hP := intervalIntegrable_bounded_mul (a := 0) (b := R) (hMeas.comp hA.norm.measurable)
      (fun r ↦ hBound ‖A r‖) (((continuous_id.pow 2).mul ((hw.continuous.comp hA).pow 2)).div_const 2)
    refine ((hK.intervalIntegrable _ _).add hP).congr (fun r _ ↦ ?_)
    change r ^ 2 * (rescaledKineticCoefficient * ‖fderiv ℝ w (A r)‖ ^ 2) +
      V ‖A r‖ * (r ^ 2 * w (A r) ^ 2 / 2) =
      r ^ 2 * (rescaledKineticCoefficient * ‖fderiv ℝ w (A r)‖ ^ 2 + V ‖A r‖ * w (A r) ^ 2 / 2)
    ring

private theorem realLinearGradient_norm_sq (A : Position →L[ℝ] ℝ) :
    ‖A‖ ^ 2 = ∑ j, (A (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
  let w := (InnerProductSpace.toDual ℝ Position).symm A
  have hRep : InnerProductSpace.toDual ℝ Position w = A :=
    (InnerProductSpace.toDual ℝ Position).apply_symm_apply A
  rw [← hRep, (InnerProductSpace.toDual ℝ Position).norm_map]
  simp_rw [InnerProductSpace.toDual_apply_apply]
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left w).symm

/-- The three-dimensional kinetic and potential energy density of a
complex-valued position slice. -/
def scatteringComplexPositionEnergyDensity (V : ℝ → ℝ) (w : Position → ℂ) (x : Position) : ℝ :=
  rescaledKineticCoefficient * (∑ j, ‖fderiv ℝ w x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2) +
    V ‖x‖ * ‖w x‖ ^ 2 / 2

private theorem scatteringComplexPositionEnergyDensity_eq_add {V : ℝ → ℝ} {w : Position → ℂ}
    (hw : Differentiable ℝ w) (x : Position) :
    scatteringComplexPositionEnergyDensity V w x =
      scatteringPositionEnergyDensity V (fun y ↦ (w y).re) x +
        scatteringPositionEnergyDensity V (fun y ↦ (w y).im) x := by
  have hRe : fderiv ℝ (fun y ↦ (w y).re) x = Complex.reCLM.comp (fderiv ℝ w x) :=
    (Complex.reCLM.hasFDerivAt.comp x (hw x).hasFDerivAt).fderiv
  have hIm : fderiv ℝ (fun y ↦ (w y).im) x = Complex.imCLM.comp (fderiv ℝ w x) :=
    (Complex.imCLM.hasFDerivAt.comp x (hw x).hasFDerivAt).fderiv
  have hNorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [scatteringComplexPositionEnergyDensity, scatteringPositionEnergyDensity, hRe, hIm,
    realLinearGradient_norm_sq, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    hNorm, Finset.sum_add_distrib]
  ring

/-- The complex slice energy is integrable on bounded balls for a bounded
measurable radial potential. -/
theorem integrableOn_scatteringComplexPositionEnergyDensity {V : ℝ → ℝ} {w : Position → ℂ}
    {C R : ℝ} (hV : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C) (hw : ContDiff ℝ 1 w) :
    IntegrableOn (scatteringComplexPositionEnergyDensity V w) (ball (0 : Position) R) volume := by
  have hR : ContDiff ℝ 1 (fun x ↦ (w x).re) := Complex.reCLM.contDiff.comp hw
  have hI : ContDiff ℝ 1 (fun x ↦ (w x).im) := Complex.imCLM.contDiff.comp hw
  refine ((integrableOn_scatteringPositionEnergyDensity hV hBound hR).add
    (integrableOn_scatteringPositionEnergyDensity hV hBound hI)).congr (Eventually.of_forall fun x ↦ ?_)
  exact (scatteringComplexPositionEnergyDensity_eq_add (hw.differentiable one_ne_zero) x).symm

theorem scatteringComplexPositionEnergyDensity_nonneg {V : ℝ → ℝ} (hV : ∀ r, 0 ≤ V r)
    (w : Position → ℂ) (x : Position) : 0 ≤ scatteringComplexPositionEnergyDensity V w x := by
  unfold scatteringComplexPositionEnergyDensity
  have := hV ‖x‖
  have := rescaledKineticCoefficient_pos
  positivity
/-- A smooth complex wave on a ball has energy at least the normalized
scattering coefficient times the spherical mean of its squared modulus. -/
theorem scatteringComplexPositionEnergy_ball_ge_surface {V f J : ℝ → ℝ}
    {w : Position → ℂ} {a R C : ℝ} (hR : 0 ≤ R) (hV : ∀ r, 0 ≤ V r)
    (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C) (hw : ContDiff ℝ 1 w)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hJ : AbsolutelyContinuousOnInterval J 0 R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → J r = rescaledKineticCoefficient * r ^ 2 * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → deriv J r = (V r * r ^ 2 / 2) * f r)
    (hBoundary : f R = 1) (hOrigin : J 0 = 0)
    (hEnd : J R = rescaledKineticCoefficient * (a / (1 - a / R))) :
    (a / (1 - a / R)) *
      ((∫ s : sphere (0 : Position) 1, ‖w (R • (s : Position))‖ ^ 2 ∂positionSphereMeasure) /
        (4 * Real.pi)) ≤
      ∫ x in ball (0 : Position) R, scatteringComplexPositionEnergyDensity V w x := by
  let wR (x : Position) := (w x).re
  let wI (x : Position) := (w x).im
  have hR' : ContDiff ℝ 1 wR := Complex.reCLM.contDiff.comp hw
  have hI' : ContDiff ℝ 1 wI := Complex.imCLM.contDiff.comp hw
  have hRe := scatteringPositionEnergy_ball_ge_surface_of_bounded hR hV hMeas hBound hR'
    hf hJ hFlux hODE hBoundary hOrigin hEnd
  have hIm := scatteringPositionEnergy_ball_ge_surface_of_bounded hR hV hMeas hBound hI'
    hf hJ hFlux hODE hBoundary hOrigin hEnd
  have hNorm (x : Position) : ‖w x‖ ^ 2 = wR x ^ 2 + wI x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [wR, wI]
    ring
  have hSurf (v : Position → ℝ) (hv : Continuous v) :
      Integrable (fun s : sphere (0 : Position) 1 ↦ v (R • (s : Position)) ^ 2) positionSphereMeasure := by
    have h : Continuous (fun s : sphere (0 : Position) 1 ↦ v (R • (s : Position)) ^ 2) := by
      fun_prop
    exact h.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  simp_rw [hNorm, scatteringComplexPositionEnergyDensity_eq_add (hw.differentiable one_ne_zero)]
  rw [integral_add (hSurf wR hR'.continuous) (hSurf wI hI'.continuous),
    integral_add (integrableOn_scatteringPositionEnergyDensity hMeas hBound hR')
      (integrableOn_scatteringPositionEnergyDensity hMeas hBound hI'), add_div, mul_add]
  exact add_le_add hRe hIm

end
end BoseEinstein

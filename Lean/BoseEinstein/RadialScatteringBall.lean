import BoseEinstein.PositionPolarIntegral
import BoseEinstein.RadialScatteringEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A local scattering lower bound on a ball

Polar disintegration turns the ray variational estimate into a ball
energy bound. The kinetic density dominates the radial derivative
because a unit-sphere direction has norm one.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set

noncomputable section

/-- The three-dimensional energy density on a position slice. -/
def scatteringPositionEnergyDensity (V : ℝ → ℝ) (w : Position → ℝ) (x : Position) : ℝ :=
  rescaledKineticCoefficient * ‖fderiv ℝ w x‖ ^ 2 + V ‖x‖ * w x ^ 2 / 2

private theorem polar_ray_for_ball (F : Position → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (s : sphere (0 : Position) 1) :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (ball (0 : Position) R).indicator F (r • (s : Position))) =
      ∫ r in 0..R, r ^ 2 * F (r • (s : Position)) := by
  let g (r : ℝ) := r ^ 2 * F (r • (s : Position))
  have hEq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ 2 * (ball (0 : Position) R).indicator F (r • (s : Position)) = (Ioo 0 R).indicator g r := by
    have hNorm : ‖r • (s : Position)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr.out.le]
    have hSet : r • (s : Position) ∈ ball (0 : Position) R ↔ r < R := by
      rw [mem_ball, dist_zero_right, hNorm]
    by_cases hsmall : r < R
    · rw [indicator_of_mem (hSet.2 hsmall), indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr, hsmall⟩)]
    · rw [indicator_of_notMem (fun h ↦ hsmall (hSet.1 h)),
        indicator_of_notMem (fun h ↦ hsmall (mem_Ioo.1 h).2), mul_zero]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioo 0 R).indicator g r :=
      setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hEq r hr)
    _ = ∫ r in Ioo 0 R, g r := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 Ioo_subset_Ioi_self]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]

private theorem integrable_ball_polar_rays {F : Position → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF : IntegrableOn F (ball (0 : Position) R) volume) :
    Integrable (fun s : sphere (0 : Position) 1 ↦ ∫ r in 0..R, r ^ 2 * F (r • (s : Position)))
      positionSphereMeasure := by
  have hInt : Integrable ((ball (0 : Position) R).indicator F) :=
    (integrable_indicator_iff measurableSet_ball).2 hF
  exact (integrable_position_polar hInt).congr (Eventually.of_forall (polar_ray_for_ball F hR))

/-- Polar integration over a ball has the same (r^2) weight as the
full-space disintegration. -/
theorem integral_position_ball_polar {F : Position → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF : IntegrableOn F (ball (0 : Position) R) volume) :
    (∫ x in ball (0 : Position) R, F x) =
      ∫ s : sphere (0 : Position) 1, (∫ r in 0..R, r ^ 2 * F (r • (s : Position))) ∂positionSphereMeasure := by
  have hInt : Integrable ((ball (0 : Position) R).indicator F) :=
    (integrable_indicator_iff measurableSet_ball).2 hF
  rw [← integral_indicator measurableSet_ball, integral_position_polar hInt]
  exact integral_congr_ae (Eventually.of_forall (polar_ray_for_ball F hR))

theorem deriv_position_ray {w : Position → ℝ} (hw : Differentiable ℝ w)
    (s : Position) (r : ℝ) :
    deriv (fun t : ℝ ↦ w (t • s)) r = fderiv ℝ w (r • s) s := by
  exact ((hw (r • s)).hasFDerivAt.comp_hasDerivAt r
    (((hasDerivAt_id r).smul_const s).congr_deriv (one_smul ℝ s))).deriv

/-- The energy inside a ball bounds the spherical mean of the squared
boundary values with the normalized scattering coefficient. -/
theorem scatteringPositionEnergy_ball_ge_surface {V f J : ℝ → ℝ} {w : Position → ℝ} {a R : ℝ}
    (hR : 0 ≤ R) (hV : ∀ r, 0 ≤ V r) (hw : ContDiff ℝ 1 w)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hJ : AbsolutelyContinuousOnInterval J 0 R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → J r = rescaledKineticCoefficient * r ^ 2 * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → deriv J r = (V r * r ^ 2 / 2) * f r)
    (hBoundary : f R = 1) (hOrigin : J 0 = 0)
    (hEnd : J R = rescaledKineticCoefficient * (a / (1 - a / R)))
    (hEnergy : IntegrableOn (scatteringPositionEnergyDensity V w) (ball (0 : Position) R) volume)
    (hRay : ∀ s : sphere (0 : Position) 1,
      IntervalIntegrable (scatteringRayEnergyDensity (fun r ↦ rescaledKineticCoefficient * r ^ 2)
        (fun r ↦ V r * r ^ 2 / 2) (fun r : ℝ ↦ w (r • (s : Position)))) volume 0 R)
    (hRayBound : ∀ s : sphere (0 : Position) 1, IntervalIntegrable
      (fun r : ℝ ↦ r ^ 2 * scatteringPositionEnergyDensity V w (r • (s : Position))) volume 0 R) :
    (a / (1 - a / R)) * ((∫ s : sphere (0 : Position) 1, w (R • (s : Position)) ^ 2 ∂positionSphereMeasure) /
      (4 * Real.pi)) ≤ ∫ x in ball (0 : Position) R, scatteringPositionEnergyDensity V w x := by
  let E := scatteringPositionEnergyDensity V w
  let A := a / (1 - a / R)
  let g (s : sphere (0 : Position) 1) := w (R • (s : Position)) ^ 2
  have hIntG : Integrable g positionSphereMeasure := by
    have hCont : Continuous g := by
      have := hw.continuous
      dsimp only [g]
      fun_prop
    exact hCont.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hInt := integrable_ball_polar_rays hR hEnergy
  have hIneq (s : sphere (0 : Position) 1) :
      rescaledKineticCoefficient * A * g s ≤ ∫ r in 0..R, r ^ 2 * E (r • (s : Position)) := by
    let F (r : ℝ) := w (r • (s : Position))
    have hF : ContDiff ℝ 1 F := hw.comp (contDiff_smul_const (s : Position))
    have hScat := radialScatteringRayEnergy_ge_scatteringLength hR hV hf hJ
      hF.contDiffOn.absolutelyContinuousOnInterval hFlux hODE hBoundary hOrigin hEnd (hRay s)
    change rescaledKineticCoefficient * A * g s ≤ radialScatteringRayEnergy V 0 R F at hScat
    apply hScat.trans
    unfold radialScatteringRayEnergy scatteringRayEnergy
    refine intervalIntegral.integral_mono_on hR (hRay s) (hRayBound s) fun r hr ↦ ?_
    have hr₀ : 0 ≤ r := hr.1
    have hNorm : ‖r • (s : Position)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr₀]
    have hGrad := deriv_position_ray (hw.differentiable one_ne_zero) (s : Position) r
    have hDeriv : deriv F r ^ 2 ≤ ‖fderiv ℝ w (r • (s : Position))‖ ^ 2 := by
      rw [show deriv F r = fderiv ℝ w (r • (s : Position)) (s : Position) from hGrad, ← sq_abs, ← Real.norm_eq_abs]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [norm_eq_of_mem_sphere s, mul_one])
    unfold scatteringRayEnergyDensity E scatteringPositionEnergyDensity
    rw [hNorm]
    change (rescaledKineticCoefficient * r ^ 2) * deriv F r ^ 2 + (V r * r ^ 2 / 2) * F r ^ 2 ≤ _
    calc
      _ ≤ (rescaledKineticCoefficient * r ^ 2) * ‖fderiv ℝ w (r • (s : Position))‖ ^ 2 +
          (V r * r ^ 2 / 2) * F r ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hDeriv
          (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg r))) le_rfl
      _ = _ := by dsimp only [F]; ring
  rw [integral_position_ball_polar hR hEnergy]
  have h := integral_mono (hIntG.const_mul (rescaledKineticCoefficient * A)) hInt hIneq
  rw [integral_const_mul] at h
  change A * ((∫ s, g s ∂positionSphereMeasure) / (4 * Real.pi)) ≤ _
  have heq : A * ((∫ s, g s ∂positionSphereMeasure) / (4 * Real.pi)) =
      (rescaledKineticCoefficient * A) * ∫ s, g s ∂positionSphereMeasure := by
    unfold rescaledKineticCoefficient
    ring
  rw [heq]
  exact h

end
end BoseEinstein

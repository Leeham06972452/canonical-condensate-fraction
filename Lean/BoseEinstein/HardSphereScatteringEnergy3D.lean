import BoseEinstein.HardSphereScatteringProfile
import BoseEinstein.PositionPolarIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-dimensional energy of the hard-sphere scattering profile

The exterior solution gives an exact radial flux. Polar integration
gives the kinetic energy in the manuscript's normalization and the
integrated absolute gradient used in the product trial.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-- The truncated hard-sphere factor on the physical position space. -/
def hardSphereScatteringFunction (a R : ℝ) (x : Position) : ℝ :=
  hardSphereScatteringProfile a R ‖x‖

theorem hardSphereScatteringFunction_mem_Icc {a R : ℝ} (ha : 0 < a) (haR : a < R) (x : Position) :
    hardSphereScatteringFunction a R x ∈ Icc (0 : ℝ) 1 :=
  hardSphereScatteringProfile_interval ha haR

theorem hardSphereScatteringFunction_zero_of_mem_core {a R : ℝ} {x : Position} (h : ‖x‖ ≤ a) :
    hardSphereScatteringFunction a R x = 0 :=
  hardSphereScatteringProfile_eq_zero_of_le h

theorem hardSphereScatteringFunction_one_of_lt_norm {a R : ℝ} (haR : a ≤ R) {x : Position} (h : R < ‖x‖) :
    hardSphereScatteringFunction a R x = 1 :=
  hardSphereScatteringProfile_eq_one_of_outer_lt haR h

private theorem ae_position_norm_ne (r : ℝ) : ∀ᵐ x : Position, ‖x‖ ≠ r := by
  have h : (sphere (0 : Position) r)ᶜ ∈ ae (volume : Measure Position) :=
    compl_mem_ae_iff.2 ((volume : Measure Position).addHaar_sphere 0 r)
  filter_upwards [h] with x hx
  intro hz
  exact hx (mem_sphere.2 (by rw [dist_zero_right, hz]))

private theorem ae_norm_fderiv_hardSphereScatteringFunction {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    ∀ᵐ x : Position, ‖fderiv ℝ (hardSphereScatteringFunction a R) x‖ =
      (Ioo a R).indicator (fun r ↦ |deriv (hardSphereRadialExterior a R) r|) ‖x‖ := by
  filter_upwards [ae_position_norm_ne a, ae_position_norm_ne R] with x hxA hxR
  by_cases hlo : ‖x‖ < a
  · have h : hardSphereScatteringFunction a R =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_mem (Iio_mem_nhds hlo)] with y (hy : ‖y‖ < a)
      exact hardSphereScatteringFunction_zero_of_mem_core hy.le
    rw [h.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero,
      indicator_of_notMem (fun hz ↦ hlo.not_gt (mem_Ioo.1 hz).1)]
  · by_cases hhi : R < ‖x‖
    · have h : hardSphereScatteringFunction a R =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [continuous_norm.continuousAt.eventually_mem (Ioi_mem_nhds hhi)] with y (hy : R < ‖y‖)
        exact hardSphereScatteringFunction_one_of_lt_norm haR.le hy
      rw [h.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero,
        indicator_of_notMem (fun hz ↦ hhi.not_gt (mem_Ioo.1 hz).2)]
    · have hx : ‖x‖ ∈ Ioo a R :=
        ⟨(le_of_not_gt hlo).lt_of_ne hxA.symm, (le_of_not_gt hhi).lt_of_ne hxR⟩
      have hFn : hardSphereScatteringFunction a R =ᶠ[𝓝 x] (hardSphereRadialExterior a R ∘ fun y : Position ↦ ‖y‖) := by
        filter_upwards [continuous_norm.continuousAt.eventually_mem (Ioo_mem_nhds hx.1 hx.2)] with y hy
        exact hardSphereScatteringProfile_eq_exterior ha (Ioo_subset_Icc_self hy)
      have hnorm : DifferentiableAt ℝ (fun y : Position ↦ ‖y‖) x :=
        (differentiableAt_id.norm ℝ (norm_pos_iff.1 (ha.trans hx.1)))
      have hf := (hasDerivAt_hardSphereRadialExterior a R (ha.trans hx.1).ne').hasFDerivAt
      have h := (DifferentiableAt.hasDerivAt (f := hardSphereRadialExterior a R) (x := ‖x‖)
        hf.differentiableAt).comp_hasFDerivAt x hnorm.hasFDerivAt
      rw [hFn.fderiv_eq, h.fderiv, norm_smul, norm_fderiv_norm hnorm, mul_one, Real.norm_eq_abs, indicator_of_mem hx]

/-- Integration of a function of the gradient reduces to the exterior
annulus, where the radial derivative is explicit. -/
theorem integral_hardSphereScatteringFunction_gradient {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (Φ : ℝ → ℝ) (hΦ : Φ 0 = 0) :
    (∫ x : Position, Φ ‖fderiv ℝ (hardSphereScatteringFunction a R) x‖) =
      4 * Real.pi * ∫ r in a..R, r ^ 2 * Φ |deriv (hardSphereRadialExterior a R) r| := by
  let u (r : ℝ) := (Ioo a R).indicator (fun r ↦ |deriv (hardSphereRadialExterior a R) r|) r
  let g (r : ℝ) := r ^ 2 * Φ |deriv (hardSphereRadialExterior a R) r|
  have hAE := (ae_norm_fderiv_hardSphereScatteringFunction ha haR).mono fun x hx ↦ congrArg Φ hx
  rw [integral_congr_ae hAE, integral_position_radial (fun r ↦ Φ (u r))]
  congr 1
  have hEq (r : ℝ) : r ^ 2 * Φ (u r) = (Ioo a R).indicator g r := by
    by_cases hr : r ∈ Ioo a R
    · simp only [u, g, indicator_of_mem hr]
    · simp only [u, indicator_of_notMem hr, hΦ, mul_zero]
  simp_rw [hEq]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  rw [inter_eq_left.2 (show Ioo a R ⊆ Ioi (0 : ℝ) from fun _ hr ↦ ha.trans hr.1)]
  rw [intervalIntegral.integral_of_le haR.le, integral_Ioc_eq_integral_Ioo]

/-- The exact hard-sphere scattering kinetic energy in physical
position coordinates, in the manuscript's rescaled units. -/
theorem hardSphereScatteringFunction_kinetic_eq {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    (∫ x : Position, rescaledKineticCoefficient * ‖fderiv ℝ (hardSphereScatteringFunction a R) x‖ ^ 2) =
      a / (1 - a / R) := by
  rw [integral_hardSphereScatteringFunction_gradient ha haR
    (fun s ↦ rescaledKineticCoefficient * s ^ 2) (by simp)]
  have h : (∫ r in a..R, r ^ 2 * (rescaledKineticCoefficient * |deriv (hardSphereRadialExterior a R) r| ^ 2)) =
      radialScatteringRayEnergy (fun _ ↦ 0) a R (hardSphereRadialExterior a R) := by
    unfold radialScatteringRayEnergy scatteringRayEnergy scatteringRayEnergyDensity
    apply intervalIntegral.integral_congr
    intro r _
    simp only [zero_mul, zero_div, add_zero, sq_abs]
    ring
  rw [h, hardSphereRadialExterior_energy_eq ha haR, ← mul_assoc, rescaledKineticCoefficient,
    mul_inv_cancel₀ (by positivity : 4 * Real.pi ≠ 0), one_mul]

/-- The integrated absolute gradient is linear in each of the two
radii. This yields the order-two small-core estimate for product trials. -/
theorem hardSphereScatteringFunction_integral_norm_fderiv_eq {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    (∫ x : Position, ‖fderiv ℝ (hardSphereScatteringFunction a R) x‖) = 4 * Real.pi * (a * R) := by
  simpa only [id_eq, hardSphereRadialExterior_integral_abs_deriv ha haR] using
    integral_hardSphereScatteringFunction_gradient ha haR id rfl

end
end BoseEinstein

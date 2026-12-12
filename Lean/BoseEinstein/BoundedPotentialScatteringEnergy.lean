import BoseEinstein.BoundedRadialScatteringProfile

/-!
# Exact energy of a bounded-potential scattering trial

The product of the radial wave and its flux is absolutely continuous.
Its derivative is the ray energy density, and its boundary change
gives the exact three-dimensional radial energy coefficient.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

/-- The bounded radial potential admits a normalized trial with energy
equal to its scattering coefficient, including the surface factor. -/
theorem exists_boundedRadialScatteringTrial {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    let a := boundedRadialScatteringLength V R₀
    ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 R ∧ f R = 1 ∧
      IntervalIntegrable (scatteringRayEnergyDensity (fun r ↦ rescaledKineticCoefficient * r ^ 2)
        (fun r ↦ V r * r ^ 2 / 2) f) volume 0 R ∧
      (4 * Real.pi) * radialScatteringRayEnergy V 0 R f = a / (1 - a / R) := by
  obtain ⟨f, J, hf, hJ, hFlux, hODE, hEnd, hOrigin, hCoeff⟩ :=
    hasNormalizedScatteringProfile_of_bounded hMeas hV hR₀ hSupp hR
  let K := scatteringRayEnergyDensity (fun r ↦ rescaledKineticCoefficient * r ^ 2)
    (fun r ↦ V r * r ^ 2 / 2) f
  let W (r : ℝ) := J r * f r
  have hAC : AbsolutelyContinuousOnInterval W 0 R := hJ.fun_mul hf
  have hEq : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → K r = deriv W r := by
    filter_upwards [hf.ae_differentiableAt, hJ.ae_differentiableAt, hFlux, hODE]
      with r hDf hDJ hF hO hr
    change K r = deriv (J * f) r
    rw [((hDJ (uIoc_subset_uIcc hr)).hasDerivAt.mul (hDf (uIoc_subset_uIcc hr)).hasDerivAt).deriv]
    rw [hF hr, hO hr]
    simp only [K, scatteringRayEnergyDensity]
    ring
  have hK : IntervalIntegrable K volume 0 R := by
    apply hAC.intervalIntegrable_deriv.congr_ae
    change ∀ᵐ r ∂volume.restrict (uIoc 0 R), deriv W r = K r
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hEq.mono (fun r hr hm ↦ (hr hm).symm)
  refine ⟨f, hf, hEnd, hK, ?_⟩
  change (4 * Real.pi) * (∫ r in 0..R, K r) = _
  rw [intervalIntegral.integral_congr_ae hEq, hAC.integral_deriv_eq_sub]
  dsimp only [W]
  rw [hOrigin, hEnd, mul_one, zero_mul, sub_zero, hCoeff, ← mul_assoc,
    rescaledKineticCoefficient, mul_inv_cancel₀ (mul_pos (by norm_num) Real.pi_pos).ne', one_mul]

end
end BoseEinstein

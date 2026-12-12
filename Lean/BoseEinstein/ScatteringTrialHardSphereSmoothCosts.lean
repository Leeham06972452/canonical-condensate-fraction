import BoseEinstein.ScatteringTrialSmoothPeriodicProfile
import BoseEinstein.ScatteringTrialPhysicalCosts

/-!
# Convergence of the smooth hard-sphere pair costs

The pair gradient estimates hold for all large smoothing indices on
the whole torus. Dominated convergence recovers the exact kinetic
coefficient and the integrated gradient norm of the annulus profile.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

theorem hardSphereTrial_radialGradient_le {a R : ℝ} (ha : 0 < a) (haR : a < R) (r : ℝ) :
    scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r ≤ (a / a ^ 2) / (1 - a / R) := by
  have hDen : 0 < 1 - a / R := sub_pos.2 ((div_lt_one (ha.trans haR)).2 haR)
  by_cases hr : r ∈ Ioo a R
  · have h₀ := div_nonneg (div_nonneg ha.le (sq_nonneg r)) hDen.le
    rw [scatteringTrialRadialGradient, indicator_of_mem hr,
      (hasDerivAt_hardSphereRadialExterior a R (ha.trans hr.1).ne').deriv, abs_of_nonneg h₀]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left ha.le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hr.1.le 2)) hDen.le
  · rw [scatteringTrialRadialGradient, indicator_of_notMem hr]
    exact div_nonneg (div_nonneg ha.le (sq_nonneg _)) hDen.le

private theorem hardSphereTrial_radialGradient_norm_le {a R : ℝ} (ha : 0 < a) (haR : a < R) (r : ℝ) :
    ‖scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r‖ ≤ (a / a ^ 2) / (1 - a / R) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (scatteringTrialRadialGradient_nonneg _ _ _ _)]
  exact hardSphereTrial_radialGradient_le ha haR r

theorem ae_tendsto_hardSphereScatteringTrialApprox_periodicGradient (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    ∀ᵐ x : Torus L, Tendsto (fun k ↦ scatteringTrialPeriodicGradient L
          (hardSphereTrialRadialApprox a R k) x) atTop
      (𝓝 (scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x)) := by
  filter_upwards [ae_hardSphereScatteringTrial_periodicGradient L ha haR hR] with x hx
  simp only [hardSphereScatteringTrialApprox_periodicGradient L ha haR hR, hx]
  exact tendsto_deriv_hardSphereTrialRadialApprox ha haR _

private theorem measurable_hardSphereTrialApprox_periodicGradient (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (k : ℕ) :
    Measurable (scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k)) := by
  have h := measurable_scatteringTrialPeriodicPair L (measurable_deriv (hardSphereTrialRadialApprox a R k))
  convert h using 1
  funext x
  exact hardSphereScatteringTrialApprox_periodicGradient L ha haR hR k x

private theorem aestronglyMeasurable_hardSphereTrial_periodicGradient (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    AEStronglyMeasurable (scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R))
      (volume : Measure (Torus L)) :=
  (measurable_scatteringTrialPeriodicPair L (measurable_scatteringTrialRadialGradient a R
      (hardSphereRadialExterior a R))).aestronglyMeasurable.congr
    ((ae_hardSphereScatteringTrial_periodicGradient L ha haR hR).mono fun _ hx ↦ hx.symm)

private theorem eventually_hardSphereTrialApprox_periodicGradient_bound (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    ∀ᶠ k in atTop, ∀ x : Torus L,
      ‖scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x‖ ≤ 2 * ((a / a ^ 2) / (1 - a / R)) := by
  filter_upwards [eventually_deriv_hardSphereTrialRadialApprox_le ha haR] with k hk
  intro x
  rw [hardSphereScatteringTrialApprox_periodicGradient L ha haR hR, Real.norm_eq_abs]
  exact (hk _).trans (mul_le_mul_of_nonneg_left (hardSphereTrial_radialGradient_le ha haR _) (by norm_num))

private theorem integrable_hardSphereTrial_periodicGradient_pow (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (p : ℕ) :
    Integrable (fun x ↦ scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x ^ p)
      (volume : Measure (Torus L)) := by
  let B := ((a / a ^ 2) / (1 - a / R)) ^ p
  apply (integrable_const B).mono' ((aestronglyMeasurable_hardSphereTrial_periodicGradient L ha haR hR).pow p)
  filter_upwards [ae_hardSphereScatteringTrial_periodicGradient L ha haR hR] with x hx
  change ‖scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x ^ p‖ ≤ B
  rw [norm_pow, hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (hardSphereTrial_radialGradient_norm_le ha haR _) p

private theorem tendsto_integral_hardSphereTrialApprox_periodicGradient_pow (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (p : ℕ) :
    Tendsto (fun k ↦ ∫ x : Torus L, scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x ^ p)
      atTop (𝓝 (∫ x : Torus L, scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x ^ p)) := by
  let B := (2 * ((a / a ^ 2) / (1 - a / R))) ^ p
  have hMeas (k : ℕ) : AEStronglyMeasurable
      (fun x ↦ scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x ^ p)
      (volume : Measure (Torus L)) :=
    ((measurable_hardSphereTrialApprox_periodicGradient L ha haR hR k).pow_const p).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (Eventually.of_forall hMeas) ?_ (integrable_const B) ?_
  · filter_upwards [eventually_hardSphereTrialApprox_periodicGradient_bound L ha haR hR] with k hk
    exact Eventually.of_forall fun x ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hk x) p
  · exact (ae_tendsto_hardSphereScatteringTrialApprox_periodicGradient L ha haR hR).mono fun _ hx ↦ hx.pow p

/-- The exact hard-sphere torus costs are limits of admissible smooth
profiles in the normalization of the physical kinetic form. -/
theorem tendsto_hardSphereScatteringTrialApprox_costs (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    Tendsto (fun k ↦ ∫ x : Torus L, rescaledKineticCoefficient *
      scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x ^ 2)
      atTop (𝓝 (a / (1 - a / R))) ∧
    Tendsto (fun k ↦ ∫ x : Torus L, scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x)
      atTop (𝓝 (4 * Real.pi * (a * R))) := by
  let g := scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R)
  have hg₀ (x : Torus L) : 0 ≤ g x := norm_nonneg _
  obtain ⟨hE, hL⟩ := hardSphereScatteringTrial_periodicMasses L ha haR hR
  have hIntE := (integrable_hardSphereTrial_periodicGradient_pow L ha haR hR 2).const_mul rescaledKineticCoefficient
  have hIntL : Integrable g (volume : Measure (Torus L)) := by
    simpa only [pow_one] using integrable_hardSphereTrial_periodicGradient_pow L ha haR hR 1
  have hNonnegE : ∀ᵐ x ∂(volume : Measure (Torus L)), 0 ≤ rescaledKineticCoefficient * g x ^ 2 :=
    Eventually.of_forall (fun x ↦ mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg (g x)))
  have hIntEqE : (∫ x : Torus L, rescaledKineticCoefficient * g x ^ 2) = a / (1 - a / R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntE hNonnegE] at hE
    have hDen : 0 < 1 - a / R := sub_pos.2 ((div_lt_one (ha.trans haR)).2 haR)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
      (div_nonneg ha.le hDen.le)).1 hE
  have hIntEqL : (∫ x : Torus L, g x) = 4 * Real.pi * (a * R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntL (Eventually.of_forall hg₀)] at hL
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg₀)
      (mul_nonneg (by positivity) (mul_nonneg ha.le (ha.trans haR).le))).1 hL
  constructor
  · rw [← hIntEqE]
    simp_rw [integral_const_mul]
    exact (tendsto_integral_hardSphereTrialApprox_periodicGradient_pow L ha haR hR 2).const_mul _
  · rw [← hIntEqL]
    simpa only [pow_one] using tendsto_integral_hardSphereTrialApprox_periodicGradient_pow L ha haR hR 1

end
end BoseEinstein

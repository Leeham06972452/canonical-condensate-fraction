import BoseEinstein.RadialScatteringEnergy

/-!
# The normalized hard-sphere scattering profile

The exterior profile vanishes at the hard core and equals one at the
outer radius. Its outward flux gives the exact energy and its radial
derivative has the required first-moment bound.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

/-- The normalized exterior hard-sphere scattering solution. -/
def hardSphereRadialExterior (a R r : ℝ) : ℝ :=
  (1 - a / r) / (1 - a / R)

/-- The truncated hard-sphere scattering solution, extended by zero in the core. -/
def hardSphereScatteringProfile (a R r : ℝ) : ℝ :=
  if r ≤ a then 0 else if r ≤ R then hardSphereRadialExterior a R r else 1

private theorem hardSphereRadial_denominator_pos {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    0 < 1 - a / R :=
  sub_pos.2 ((div_lt_one (ha.trans haR)).2 haR)

theorem hardSphereRadialExterior_at_core {a R : ℝ} (ha : 0 < a) :
    hardSphereRadialExterior a R a = 0 := by
  rw [hardSphereRadialExterior, div_self ha.ne', sub_self, zero_div]

theorem hardSphereRadialExterior_at_outerRadius {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    hardSphereRadialExterior a R R = 1 :=
  div_self (hardSphereRadial_denominator_pos ha haR).ne'

theorem hardSphereScatteringProfile_interval {a R r : ℝ} (ha : 0 < a) (haR : a < R) :
    hardSphereScatteringProfile a R r ∈ Icc (0 : ℝ) 1 := by
  unfold hardSphereScatteringProfile
  split_ifs with h₁ h₂
  · exact ⟨le_rfl, zero_le_one⟩
  · have hr : 0 < r := ha.trans (lt_of_not_ge h₁)
    have h := hardSphereRadial_denominator_pos ha haR
    refine ⟨div_nonneg (sub_nonneg.2 ((div_le_one hr).2 (le_of_lt (lt_of_not_ge h₁)))) h.le, ?_⟩
    exact (div_le_one h).2 (sub_le_sub_left (div_le_div_of_nonneg_left ha.le hr h₂) _)
  · exact ⟨zero_le_one, le_rfl⟩

theorem hardSphereScatteringProfile_eq_zero_of_le {a R r : ℝ} (h : r ≤ a) :
    hardSphereScatteringProfile a R r = 0 := by rw [hardSphereScatteringProfile, ite_eq_left h]

theorem hardSphereScatteringProfile_eq_one_of_outer_lt {a R r : ℝ} (haR : a ≤ R) (h : R < r) :
    hardSphereScatteringProfile a R r = 1 := by
  rw [hardSphereScatteringProfile, ite_eq_right (not_le.2 (haR.trans_lt h)), ite_eq_right h.not_ge]

theorem hardSphereScatteringProfile_eq_exterior {a R r : ℝ} (ha : 0 < a)
    (hr : r ∈ Icc a R) : hardSphereScatteringProfile a R r = hardSphereRadialExterior a R r := by
  by_cases h : r ≤ a
  · have he : r = a := le_antisymm h hr.1
    rw [hardSphereScatteringProfile_eq_zero_of_le h, he, hardSphereRadialExterior_at_core ha]
  · rw [hardSphereScatteringProfile, ite_eq_right h, ite_eq_left hr.2]

theorem hasDerivAt_hardSphereRadialExterior (a R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (hardSphereRadialExterior a R) ((a / r ^ 2) / (1 - a / R)) r := by
  have h := (hasDerivAt_const r a).div (hasDerivAt_id r) hr
  have hf := ((hasDerivAt_const r (1 : ℝ)).sub h).div_const (1 - a / R)
  unfold hardSphereRadialExterior
  convert hf using 1 <;> simp [← neg_div]

theorem hardSphereRadialExterior_flux (a R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * deriv (hardSphereRadialExterior a R) r = a / (1 - a / R) := by
  rw [(hasDerivAt_hardSphereRadialExterior a R hr).deriv, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hr)]

private theorem hardSphereRadialExterior_absolutelyContinuousOnInterval {a R : ℝ}
    (ha : 0 < a) (haR : a ≤ R) : AbsolutelyContinuousOnInterval (hardSphereRadialExterior a R) a R := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  have hpos (r : ℝ) (hr : r ∈ uIcc a R) : r ≠ 0 :=
    (ha.trans_le ((uIcc_of_le haR ▸ hr).1)).ne'
  unfold hardSphereRadialExterior
  exact (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hpos)).div_const _

private theorem hardSphereRadialExterior_energy_integrable {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    IntervalIntegrable (scatteringRayEnergyDensity (fun r ↦ rescaledKineticCoefficient * r ^ 2)
      (fun _ ↦ 0) (hardSphereRadialExterior a R)) volume a R := by
  let g (r : ℝ) := rescaledKineticCoefficient * r ^ 2 * ((a / r ^ 2) / (1 - a / R)) ^ 2
  have hd : ContinuousOn (fun r : ℝ ↦ r ^ 2) (uIcc a R) := (continuous_id.pow 2).continuousOn
  have hne (r : ℝ) (hr : r ∈ uIcc a R) : r ^ 2 ≠ 0 :=
    pow_ne_zero _ ((ha.trans_le ((uIcc_of_le haR ▸ hr).1)).ne')
  have hg : ContinuousOn g (uIcc a R) :=
    (continuousOn_const.mul hd).mul (((continuousOn_const.div hd hne).div_const _).pow 2)
  refine hg.intervalIntegrable.congr_uIoo fun r hr ↦ ?_
  have hr₀ : 0 < r := ha.trans ((uIoo_of_le haR ▸ hr).1)
  simp only [g, scatteringRayEnergyDensity, (hasDerivAt_hardSphereRadialExterior a R hr₀.ne').deriv,
    zero_mul, add_zero]

/-- The radial energy of the normalized hard-sphere profile is its
surface flux, before integrating over the sphere. -/
theorem hardSphereRadialExterior_energy_eq {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    radialScatteringRayEnergy (fun _ ↦ 0) a R (hardSphereRadialExterior a R) =
      rescaledKineticCoefficient * (a / (1 - a / R)) := by
  let J (_ : ℝ) := rescaledKineticCoefficient * (a / (1 - a / R))
  have hJ : AbsolutelyContinuousOnInterval J a R :=
    (contDiff_const.contDiffOn : ContDiffOn ℝ 1 J (uIcc a R)).absolutelyContinuousOnInterval
  have hFlux : ∀ᵐ r : ℝ, r ∈ uIoc a R →
      J r = rescaledKineticCoefficient * r ^ 2 * deriv (hardSphereRadialExterior a R) r :=
    Eventually.of_forall fun r hr ↦ by
      have hr₀ : 0 < r := ha.trans ((uIoc_of_le haR.le ▸ hr).1)
      rw [mul_assoc, hardSphereRadialExterior_flux a R hr₀.ne']
  have hODE : ∀ᵐ r : ℝ, r ∈ uIoc a R → deriv J r = (0 * r ^ 2 / 2) * hardSphereRadialExterior a R r :=
    Eventually.of_forall fun r _ ↦ by simp only [J, deriv_const, zero_mul, zero_div]
  have h := scatteringRayEnergy_eq_boundary (hardSphereRadialExterior_absolutelyContinuousOnInterval ha haR.le)
    hJ hFlux hODE (hardSphereRadialExterior_at_outerRadius ha haR)
  have hInner : J a * hardSphereRadialExterior a R a = 0 := by rw [hardSphereRadialExterior_at_core ha, mul_zero]
  have hEnergy := hardSphereRadialExterior_energy_integrable ha haR.le
  have hq : (fun r : ℝ ↦ (0 : ℝ) * r ^ 2 / 2) = fun _ ↦ 0 := by funext r; simp only [zero_mul, zero_div]
  rw [hq] at h
  unfold radialScatteringRayEnergy
  rw [hq]
  exact h hInner hEnergy

/-- The integral of the absolute radial derivative has the exact
normalization used in the hard-sphere trial. -/
theorem hardSphereRadialExterior_integral_abs_deriv {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    (∫ r in a..R, r ^ 2 * |deriv (hardSphereRadialExterior a R) r|) = a * R := by
  have hD := hardSphereRadial_denominator_pos ha haR
  have hEq : ∀ᵐ r : ℝ, r ∈ uIoc a R →
      r ^ 2 * |deriv (hardSphereRadialExterior a R) r| = a / (1 - a / R) :=
    Eventually.of_forall fun r hr ↦ by
      have hr₀ : 0 < r := ha.trans ((uIoc_of_le haR.le ▸ hr).1)
      have hd : 0 ≤ deriv (hardSphereRadialExterior a R) r := by
        rw [(hasDerivAt_hardSphereRadialExterior a R hr₀.ne').deriv]
        exact div_nonneg (div_nonneg ha.le (sq_nonneg r)) hD.le
      rw [abs_of_nonneg hd, hardSphereRadialExterior_flux a R hr₀.ne']
  rw [intervalIntegral.integral_congr_ae hEq, intervalIntegral.integral_const, smul_eq_mul,
    show 1 - a / R = (R - a) / R by field_simp [(ha.trans haR).ne']]
  field_simp [(ha.trans haR).ne', (sub_pos.2 haR).ne']

end
end BoseEinstein

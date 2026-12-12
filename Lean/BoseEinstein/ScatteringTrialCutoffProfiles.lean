import BoseEinstein.HardSphereScatteringEnergy3D
import BoseEinstein.BoundedRepulsionScattering
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Cutoff profiles and their scattering costs

The radial gradient is taken on the active interval. The boundary spheres
have zero volume, so its values at the endpoints can be set to zero.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The norm of the radial gradient on an annulus, extended by zero. -/
def scatteringTrialRadialGradient (a R : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo a R).indicator (fun r ↦ |deriv f r|)

theorem measurable_scatteringTrialRadialGradient (a R : ℝ) (f : ℝ → ℝ) :
    Measurable (scatteringTrialRadialGradient a R f) :=
  (measurable_deriv f).abs.indicator measurableSet_Ioo

theorem scatteringTrialRadialGradient_nonneg (a R : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    0 ≤ scatteringTrialRadialGradient a R f r :=
  indicator_nonneg (fun _ _ ↦ abs_nonneg _) _

theorem scatteringTrialRadialGradient_eq_zero_of_outer_lt (a : ℝ) {R r : ℝ}
    (f : ℝ → ℝ) (hr : R < r) : scatteringTrialRadialGradient a R f r = 0 :=
  indicator_of_notMem (fun h ↦ hr.not_gt h.2) _

theorem continuous_hardSphereScatteringProfile {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    Continuous (hardSphereScatteringProfile a R) := by
  have hClamp : ∀ r : ℝ, max a (min r R) ∈ Icc a R :=
    fun r ↦ ⟨le_max_left _ _, max_le haR.le (min_le_right _ _)⟩
  have hExt : ContinuousOn (hardSphereRadialExterior a R) (Icc a R) := by
    unfold hardSphereRadialExterior
    exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun r hr ↦ (ha.trans_le hr.1).ne')).div_const _
  have hC : Continuous (fun r ↦ hardSphereRadialExterior a R (max a (min r R))) := by
    exact hExt.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hClamp
  convert hC using 1
  funext r
  by_cases h : r ≤ a
  · rw [hardSphereScatteringProfile_eq_zero_of_le h, min_eq_left (h.trans haR.le), max_eq_left h,
      hardSphereRadialExterior_at_core ha]
  · by_cases hR : r ≤ R
    · rw [min_eq_left hR, max_eq_right (le_of_not_ge h),
        hardSphereScatteringProfile_eq_exterior ha ⟨le_of_not_ge h, hR⟩]
    · rw [min_eq_right (le_of_not_ge hR), max_eq_right haR.le,
        hardSphereScatteringProfile_eq_one_of_outer_lt haR.le (lt_of_not_ge hR),
        hardSphereRadialExterior_at_outerRadius ha haR]

private theorem scatteringTrial_radialIntegral_interval {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    {K : ℝ → ℝ} (hInt : IntervalIntegrable (fun r ↦ r ^ 2 * K r) volume a R) :
    Integrable (fun x : Position ↦ (Ioo a R).indicator K ‖x‖) ∧
    (∫ x : Position, (Ioo a R).indicator K ‖x‖) =
      (4 * Real.pi) * ∫ r in a..R, r ^ 2 * K r := by
  have hWeight (r : ℝ) : r ^ 2 * (Ioo a R).indicator K r =
      (Ioo a R).indicator (fun r ↦ r ^ 2 * K r) r := by
    by_cases h : r ∈ Ioo a R <;> simp [h]
  have hSubset : Ioo a R ⊆ Ioi (0 : ℝ) := fun _ h ↦ ha.trans_lt h.1
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure Position)]
    have hDim : Module.finrank ℝ Position = 3 := by simp [Position]
    simp_rw [hDim, show (3 : ℕ) - 1 = 2 by decide, smul_eq_mul, hWeight]
    rw [integrableOn_indicator_iff measurableSet_Ioo, inter_eq_left.2 hSubset]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le haR).1 hInt
  · rw [integral_position_radial]
    congr 1
    simp_rw [hWeight]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 hSubset, intervalIntegral.integral_of_le haR, integral_Ioc_eq_integral_Ioo]

/-- The hard-sphere gradient has exactly the integrated norm obtained from
the exterior profile. Both radii enter linearly. -/
theorem hardSphereScatteringRadialGradient_integral {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    Integrable (fun x : Position ↦ scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) ‖x‖) ∧
    (∫ x : Position, scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) ‖x‖) =
      (4 * Real.pi) * (a * R) := by
  have hC : ContinuousOn (fun r : ℝ ↦ r ^ 2 * |(a / r ^ 2) / (1 - a / R)|) (uIcc a R) := by
    have hpow : ContinuousOn (fun r : ℝ ↦ r ^ 2) (uIcc a R) := (continuous_id.pow 2).continuousOn
    exact hpow.mul ((((continuousOn_const.div hpow fun r hr ↦
      pow_ne_zero _ (ha.trans_le ((uIcc_of_le haR.le ▸ hr).1)).ne').div_const _).abs))
  have hInt : IntervalIntegrable (fun r ↦ r ^ 2 * |deriv (hardSphereRadialExterior a R) r|) volume a R :=
    hC.intervalIntegrable.congr_uIoo fun r hr ↦ by
      rw [(hasDerivAt_hardSphereRadialExterior a R (ha.trans ((uIoo_of_le haR.le ▸ hr).1)).ne').deriv]
  have h := scatteringTrial_radialIntegral_interval ha.le haR.le hInt
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hardSphereRadialExterior_integral_abs_deriv ha haR]

/-- The hard-sphere pair kernel carries only the kinetic cost. -/
theorem hardSphereScatteringRadialEnergy_integral {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    Integrable (fun x : Position ↦ rescaledKineticCoefficient *
      scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) ‖x‖ ^ 2) ∧
    (∫ x : Position, rescaledKineticCoefficient *
      scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) ‖x‖ ^ 2) = a / (1 - a / R) := by
  let c := rescaledKineticCoefficient
  let g := hardSphereRadialExterior a R
  have hC : ContinuousOn (fun r : ℝ ↦ r ^ 2 * (c * ((a / r ^ 2) / (1 - a / R)) ^ 2)) (uIcc a R) := by
    have hpow : ContinuousOn (fun r : ℝ ↦ r ^ 2) (uIcc a R) := (continuous_id.pow 2).continuousOn
    exact hpow.mul (continuousOn_const.mul ((((continuousOn_const.div hpow fun r hr ↦
      pow_ne_zero _ (ha.trans_le ((uIcc_of_le haR.le ▸ hr).1)).ne').div_const _).pow 2)))
  have hInt : IntervalIntegrable (fun r ↦ r ^ 2 * (c * |deriv g r| ^ 2)) volume a R :=
    hC.intervalIntegrable.congr_uIoo fun r hr ↦ by
      rw [sq_abs, show deriv g r = _ from
        (hasDerivAt_hardSphereRadialExterior a R (ha.trans ((uIoo_of_le haR.le ▸ hr).1)).ne').deriv]
  have hEq (r : ℝ) : c * scatteringTrialRadialGradient a R g r ^ 2 =
      (Ioo a R).indicator (fun r ↦ c * |deriv g r| ^ 2) r := by
    by_cases h : r ∈ Ioo a R <;> simp [scatteringTrialRadialGradient, h]
  change Integrable (fun x : Position ↦ c * scatteringTrialRadialGradient a R g ‖x‖ ^ 2) ∧
    (∫ x : Position, c * scatteringTrialRadialGradient a R g ‖x‖ ^ 2) = _
  simp_rw [hEq]
  have h := scatteringTrial_radialIntegral_interval ha.le haR.le hInt
  refine ⟨h.1, h.2.trans ?_⟩
  have hEnergy : (∫ r in a..R, r ^ 2 * (c * |deriv g r| ^ 2)) =
      radialScatteringRayEnergy (fun _ ↦ 0) a R g := by
    unfold radialScatteringRayEnergy scatteringRayEnergy scatteringRayEnergyDensity
    apply intervalIntegral.integral_congr
    intro r _
    simp only [zero_mul, zero_div, add_zero, sq_abs]
    dsimp only [c]
    ring
  rw [hEnergy, hardSphereRadialExterior_energy_eq ha haR, ← mul_assoc,
    show (4 * Real.pi) * c = 1 from mul_inv_cancel₀ (by positivity), one_mul]

/-- The bounded scattering factor is the normalized regular solution up to
the cutoff and is identically one outside. -/
def boundedScatteringRadialCutoff (V : ℝ → ℝ) (R r : ℝ) : ℝ :=
  if r ≤ R then boundedScatteringRadialInterior V R r else 1

private theorem scatteringReducedCoefficient_bounded {V : ℝ → ℝ} {C : ℝ}
    (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (r : ℝ) :
    scatteringReducedCoefficient V r ∈ Icc (0 : ℝ) (C / (2 * rescaledKineticCoefficient)) :=
  ⟨div_nonneg (hV r).1 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le),
    div_le_div_of_nonneg_right (hV r).2 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)⟩

/-- Outside the repulsion, the normalized bounded profile is the
scattering solution divided by its value at the cutoff. -/
theorem boundedScatteringRadialInterior_eq_exterior {V : ℝ → ℝ} {C R₀ R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hR : R₀ ≤ R) (hr : R₀ ≤ r) :
    let a := boundedRadialScatteringLength V R₀
    boundedScatteringRadialInterior V R r = (1 - a / r) / (1 - a / R) := by
  let q := scatteringReducedCoefficient V
  let a := boundedRadialScatteringLength V R₀
  let B := 1 + scatteringReducedPrimitive q R₀
  have hq : Measurable q := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hqB := scatteringReducedCoefficient_bounded hV
  have hqSupp (t : ℝ) (ht : R₀ < t) : q t = 0 := by
    simp only [q, scatteringReducedCoefficient, hSupp t ht, zero_div]
  have hB : 0 < B := by
    dsimp only [B]
    linarith [scatteringReducedPrimitive_nonneg hq hqB hR₀.le]
  have hPos := hR₀.trans_le hR
  have hrPos := hR₀.trans_le hr
  have haR : a < R := (boundedRadialScatteringLength_nonneg_lt hMeas hV hR₀).2.trans_le hR
  have hDen : 0 < 1 - a / R := sub_pos.2 ((div_lt_one hPos).2 haR)
  have hExt (t : ℝ) (ht : R₀ ≤ t) : scatteringReducedSolution q t = B * (t - a) :=
    scatteringReducedSolution_eq_exterior hq hqB hR₀.le hqSupp ht
  change (R / scatteringReducedSolution q R) * scatteringRadialRatio q r = _
  rw [scatteringRadialRatio, ite_eq_left hrPos, hExt R hR, hExt r hr]
  change (R / (B * (R - a))) * (B * (r - a) / r) = (1 - a / r) / (1 - a / R)
  field_simp [hB.ne', (sub_pos.2 haR).ne', hrPos.ne', hPos.ne', hDen.ne']

/-- The inner derivative at the bounded cutoff is the exterior flux
derivative, since the cutoff is beyond the repulsion's range. -/
theorem boundedScatteringRadialInterior_deriv_at_cutoff {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hR : R₀ < R) :
    let a := boundedRadialScatteringLength V R₀
    deriv (boundedScatteringRadialInterior V R) R = (a / R ^ 2) / (1 - a / R) := by
  let a := boundedRadialScatteringLength V R₀
  have hEq : boundedScatteringRadialInterior V R =ᶠ[𝓝 R] hardSphereRadialExterior a R := by
    filter_upwards [Ioi_mem_nhds hR] with t ht
    exact boundedScatteringRadialInterior_eq_exterior hMeas hV hR₀ hSupp hR.le ht.le
  rw [hEq.deriv_eq, (hasDerivAt_hardSphereRadialExterior a R (hR₀.trans hR).ne').deriv]

theorem boundedScatteringRadialInterior_hasDerivAt {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (hr : 0 < r) :
    HasDerivAt (boundedScatteringRadialInterior V R) (deriv (boundedScatteringRadialInterior V R) r) r :=
  ((hasDerivAt_scatteringRadialRatio (hMeas.div_const (2 * rescaledKineticCoefficient))
    (scatteringReducedCoefficient_bounded hV) hr).const_mul
      (R / scatteringReducedSolution (scatteringReducedCoefficient V) R)).differentiableAt.hasDerivAt

private theorem boundedScatteringRadialInterior_nonneg {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    0 ≤ boundedScatteringRadialInterior V R r := by
  have hq : Measurable (scatteringReducedCoefficient V) := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hB := scatteringReducedCoefficient_bounded hV
  exact mul_nonneg (div_nonneg hR (hR.trans (scatteringReducedSolution_bounds hq hB hR).1))
    (zero_le_one.trans (scatteringRadialRatio_bounds hq hB hr).1)

private theorem boundedScatteringRadialInterior_deriv_nonneg {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) (hr : 0 < r) :
    0 ≤ deriv (boundedScatteringRadialInterior V R) r := by
  have hq : Measurable (scatteringReducedCoefficient V) := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hB := scatteringReducedCoefficient_bounded hV
  have hd := ((hasDerivAt_scatteringRadialRatio hq hB hr).const_mul
    (R / scatteringReducedSolution (scatteringReducedCoefficient V) R)).deriv
  unfold boundedScatteringRadialInterior
  rw [hd]
  exact mul_nonneg (div_nonneg hR (hR.trans (scatteringReducedSolution_bounds hq hB hR).1))
    (div_nonneg (sub_nonneg.2 (scatteringReducedSolution_le_mul_slope hq hB hr.le)) (sq_nonneg _))

theorem boundedScatteringRadialCutoff_eq_one {V : ℝ → ℝ} {R r : ℝ} (hr : R < r) :
    boundedScatteringRadialCutoff V R r = 1 := ite_eq_right hr.not_ge

theorem boundedScatteringRadialCutoff_mem_Icc {V : ℝ → ℝ} {C R₀ R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) (hr : 0 ≤ r) :
    boundedScatteringRadialCutoff V R r ∈ Icc (0 : ℝ) 1 := by
  by_cases h : r ≤ R
  · obtain ⟨J, hAC, _, _, _, hEnd, _, _⟩ := boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hR
    have hPos := (hR₀.trans_le hR).le
    rw [boundedScatteringRadialCutoff, ite_eq_left h, ← hEnd]
    refine ⟨boundedScatteringRadialInterior_nonneg hMeas hV hPos hr, ?_⟩
    have hm : MonotoneOn (boundedScatteringRadialInterior V R) (Icc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) (uIcc_of_le hPos ▸ hAC.continuousOn) ?_ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (boundedScatteringRadialInterior_hasDerivAt hMeas hV ht.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        exact fun t ht ↦ boundedScatteringRadialInterior_deriv_nonneg hMeas hV hPos ht.1
    exact hm ⟨hr, h⟩ ⟨hPos, le_rfl⟩ h
  · rw [boundedScatteringRadialCutoff, ite_eq_right h]
    exact ⟨zero_le_one, le_rfl⟩

theorem continuousOn_boundedScatteringRadialCutoff {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    ContinuousOn (boundedScatteringRadialCutoff V R) (Ici 0) := by
  obtain ⟨J, hAC, _, _, _, hEnd, _, _⟩ := boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hR
  have hPos := (hR₀.trans_le hR).le
  have hC : ContinuousOn (boundedScatteringRadialInterior V R) (Icc 0 R) :=
    uIcc_of_le hPos ▸ hAC.continuousOn
  intro r hr
  have hEq : boundedScatteringRadialCutoff V R =ᶠ[𝓝[Ici 0] r]
      (fun t ↦ boundedScatteringRadialInterior V R (min t R)) := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ≤ R
    · simp only [boundedScatteringRadialCutoff, ite_eq_left ht, min_eq_left ht]
    · simp only [boundedScatteringRadialCutoff, ite_eq_right ht, min_eq_right (le_of_not_ge ht), hEnd]
  apply ((hC.comp (continuous_id.min continuous_const).continuousOn (fun t ht ↦
    ⟨le_min ht hPos, min_le_right _ _⟩)) r hr).congr_of_eventuallyEq hEq
  exact hEq.self_of_nhdsWithin hr

theorem continuous_boundedScatteringRadialCutoff {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    Continuous (boundedScatteringRadialCutoff V R) := by
  have hC := (continuousOn_boundedScatteringRadialCutoff hMeas hV hR₀ hSupp hR).comp_continuous
    (continuous_id.max (continuous_const (y := (0 : ℝ)))) (fun r ↦ le_max_right r 0)
  convert hC using 1
  funext r
  change boundedScatteringRadialCutoff V R r = boundedScatteringRadialCutoff V R (max r 0)
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · have hNeg := le_of_not_ge hr
    have hR' := (hR₀.trans_le hR).le
    rw [max_eq_right hNeg, boundedScatteringRadialCutoff, ite_eq_left (hNeg.trans hR'),
      boundedScatteringRadialCutoff, ite_eq_left hR']
    simp only [boundedScatteringRadialInterior, scatteringRadialRatio,
      ite_eq_right (not_lt_of_ge hNeg), ite_eq_right (lt_irrefl _)]

/-- The (L^1) gradient cost of the bounded cutoff is at most the surface
area of its outer sphere, using monotonicity of the regular solution. -/
theorem boundedScatteringRadialGradient_integral {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    let g := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior V R)
    Integrable (fun x : Position ↦ g ‖x‖) ∧
    (∫ x : Position, g ‖x‖) ≤ 4 * Real.pi * R ^ 2 := by
  obtain ⟨J, hAC, _, _, _, hEnd, _, _⟩ := boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hR
  let f := boundedScatteringRadialInterior V R
  have hPos := (hR₀.trans_le hR).le
  have hWeight : IntervalIntegrable (fun r ↦ r ^ 2 * |deriv f r|) volume 0 R := by
    have hC : ContinuousOn (fun r : ℝ ↦ r ^ 2) (uIcc 0 R) := (continuous_id.pow 2).continuousOn
    simpa only [mul_comm] using hAC.intervalIntegrable_deriv.abs.mul_continuousOn hC
  have hRadial := scatteringTrial_radialIntegral_interval (a := 0) le_rfl hPos hWeight
  refine ⟨hRadial.1, ?_⟩
  rw [scatteringTrialRadialGradient, hRadial.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ r in 0..R, R ^ 2 * deriv f r := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hPos hWeight
        (hAC.intervalIntegrable_deriv.const_mul (R ^ 2)) fun r hr ↦ ?_
      have hd := boundedScatteringRadialInterior_deriv_nonneg hMeas hV hPos hr.1
      rw [abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le 2) hd
    _ = R ^ 2 * (1 - f 0) := by rw [intervalIntegral.integral_const_mul, hAC.integral_deriv_eq_sub, hEnd]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (boundedScatteringRadialInterior_nonneg hMeas hV hPos le_rfl)) (sq_nonneg R)

/-- The bounded cutoff has the exact integrated pair energy, including
half the bounded repulsion by the ordered-pair convention. -/
theorem boundedScatteringRadialEnergy_integral {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    let f := boundedScatteringRadialCutoff V R
    let g := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior V R)
    let K (r : ℝ) := rescaledKineticCoefficient * g r ^ 2 + V r / 2 * f r ^ 2
    Integrable (fun x : Position ↦ K ‖x‖) ∧
    (∫ x : Position, K ‖x‖) = boundedRadialScatteringLength V R₀ /
      (1 - boundedRadialScatteringLength V R₀ / R) := by
  let c := rescaledKineticCoefficient
  let f := boundedScatteringRadialInterior V R
  let JCost (r : ℝ) := c * |deriv f r| ^ 2 + V r / 2 * f r ^ 2
  let P := scatteringRayEnergyDensity (fun r ↦ c * r ^ 2) (fun r ↦ V r * r ^ 2 / 2) f
  obtain ⟨J, hAC, hJ, hFlux, hODE, hEnd, hOrigin, hCoeff⟩ :=
    boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hR
  have hPos := (hR₀.trans_le hR).le
  have hProd : AbsolutelyContinuousOnInterval (fun r ↦ J r * f r) 0 R := hJ.fun_mul hAC
  have hEq : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → deriv (fun t ↦ J t * f t) r = P r := by
    filter_upwards [hAC.ae_differentiableAt, hJ.ae_differentiableAt, hFlux, hODE] with r hf hJ' hF hO hr
    change deriv (J * boundedScatteringRadialInterior V R) r = P r
    rw [((hJ' (uIoc_subset_uIcc hr)).hasDerivAt.mul (hf (uIoc_subset_uIcc hr)).hasDerivAt).deriv,
      hF hr, hO hr]
    simp only [P, scatteringRayEnergyDensity]
    dsimp only [c, f]
    ring
  have hP : IntervalIntegrable P volume 0 R := hProd.intervalIntegrable_deriv.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 hEq)
  have hWeight (r : ℝ) : r ^ 2 * JCost r = P r := by
    simp only [JCost, P, scatteringRayEnergyDensity, sq_abs]
    ring
  have hRadial := scatteringTrial_radialIntegral_interval (K := JCost) (a := 0) le_rfl hPos
    (by simpa only [hWeight] using hP)
  have hAE : ∀ᵐ x : Position, c * scatteringTrialRadialGradient 0 R f ‖x‖ ^ 2 +
      V ‖x‖ / 2 * boundedScatteringRadialCutoff V R ‖x‖ ^ 2 = (Ioo 0 R).indicator JCost ‖x‖ := by
    have hSphere (r : ℝ) : ∀ᵐ x : Position, ‖x‖ ≠ r := by
      filter_upwards [compl_mem_ae_iff.2 ((volume : Measure Position).addHaar_sphere 0 r)] with x hx
      exact fun h ↦ hx (by simpa only [Metric.mem_sphere, dist_zero_right] using h)
    filter_upwards [hSphere 0, hSphere R] with x hx₀ hxR
    by_cases hx : ‖x‖ < R
    · have hxI : ‖x‖ ∈ Ioo (0 : ℝ) R := ⟨(norm_nonneg _).lt_of_ne hx₀.symm, hx⟩
      simp [scatteringTrialRadialGradient, boundedScatteringRadialCutoff, hxI, hx.le, JCost, f]
    · have hx' : R < ‖x‖ := (le_of_not_gt hx).lt_of_ne hxR.symm
      rw [scatteringTrialRadialGradient_eq_zero_of_outer_lt _ f hx', hSupp _ (hR.trans_lt hx'),
        indicator_of_notMem (fun h ↦ hx h.2)]
      simp
  refine ⟨hRadial.1.congr (hAE.mono fun _ h ↦ h.symm), ?_⟩
  dsimp only
  rw [integral_congr_ae hAE, hRadial.2]
  simp_rw [hWeight]
  rw [intervalIntegral.integral_congr_ae (hEq.mono fun r h hr ↦ (h hr).symm),
    hProd.integral_deriv_eq_sub]
  rw [show f R = 1 from hEnd, hOrigin, mul_one, zero_mul, sub_zero, hCoeff, ← mul_assoc,
    show (4 * Real.pi) * rescaledKineticCoefficient = 1 from mul_inv_cancel₀ (by positivity), one_mul]

end
end BoseEinstein

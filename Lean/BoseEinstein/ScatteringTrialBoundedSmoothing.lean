import BoseEinstein.ScatteringTrialBernsteinSmoothing
import BoseEinstein.ScatteringTrialSmoothPeriodicProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth bounded-potential scattering factors

Integrate the tapered Bernstein approximation of the regular derivative,
using the original positive value at the origin. Normalize at the same
outer radius as the exact scattering solution.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology unitInterval

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem scaled_radius_mem_Icc {R : ℝ} (hR : 0 < R) (x : I) : (R * (x : ℝ)) ∈ Icc (0 : ℝ) R :=
  ⟨mul_nonneg hR.le x.property.1, mul_le_of_le_one_right hR.le x.property.2⟩

/-- The continuous normalized radial derivative in unit-interval coordinates. -/
def boundedScatteringTrialDerivativeData {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) : C(I, ℝ) where
  toFun x := boundedScatteringRadialDerivative V R (R * (x : ℝ))
  continuous_toFun := (continuousOn_boundedScatteringRadialDerivative hMeas hV hR).comp_continuous
    (continuous_subtype_val.const_mul R) (scaled_radius_mem_Icc hR)

private theorem exists_boundedScatteringTrialDerivativeData_range {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, boundedScatteringTrialDerivativeData hMeas hV hR x ∈ Icc (0 : ℝ) B := by
  let g := boundedScatteringTrialDerivativeData hMeas hV hR
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  exact ⟨B, (norm_nonneg (g 0)).trans (hB 0 (mem_univ _)), fun x ↦
    ⟨boundedScatteringRadialDerivative_nonneg hMeas hV hR (scaled_radius_mem_Icc hR x),
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB x (mem_univ _))⟩⟩

private theorem tendsto_boundedScatteringTrialBernsteinGradient {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R) :
    Tendsto (fun k ↦ scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k r)
      atTop (𝓝 (boundedScatteringRadialDerivative V R r)) := by
  have h := tendsto_scatteringTrialBernsteinGradient hR (boundedScatteringTrialDerivativeData hMeas hV hR) hr
  change Tendsto _ atTop (𝓝 (boundedScatteringRadialDerivative V R (R * (r / R)))) at h
  have hScale : R * (r / R) = r := by field_simp [hR.ne']
  rwa [hScale] at h

private theorem tendsto_boundedScatteringTrialBernsteinGradient_primitive {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    Tendsto (fun k ↦ ∫ t in 0..r, scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k t)
      atTop (𝓝 (boundedScatteringRadialInterior V R r - boundedScatteringRadialInterior V R 0)) := by
  obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialDerivativeData_range hMeas hV hR
  rw [← boundedScatteringRadialDerivative_primitive hMeas hV hr]
  simp_rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun k ↦ (contDiff_scatteringTrialBernsteinGradient R _ k).continuous.aestronglyMeasurable)
    (integrable_const B) (fun k ↦ Eventually.of_forall fun t ↦ ?_) ?_
  · obtain ⟨h₀, h₁⟩ := scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k t
    rwa [Real.norm_of_nonneg h₀]
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ tendsto_boundedScatteringTrialBernsteinGradient hMeas hV hR
      ⟨ht.1, ht.2.trans_le hr.2⟩

/-- The smoothed radial cutoff, with a positive inner value
and the same constant outer tail. -/
def boundedScatteringTrialRadialApprox {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) (r : ℝ) : ℝ :=
  let D := boundedScatteringRadialInterior V R 0
  let g := boundedScatteringTrialDerivativeData hMeas hV hR
  (D + ∫ t in 0..r, scatteringTrialBernsteinGradient R g k t) /
    (D + ∫ t in 0..R, scatteringTrialBernsteinGradient R g k t)

private theorem boundedScatteringTrialRadialApprox_mass_pos {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) :
    0 < boundedScatteringRadialInterior V R 0 +
      ∫ t in 0..R, scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k t := by
  obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialDerivativeData_range hMeas hV hR
  exact add_pos_of_pos_of_nonneg (boundedScatteringRadialInterior_origin_pos hMeas hV hR)
    (intervalIntegral.integral_nonneg_of_forall hR.le
      (fun t ↦ (scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k t).1))

private theorem boundedScatteringTrialRadialApprox_inner {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((k : ℝ) + 1)) :
    boundedScatteringTrialRadialApprox hMeas hV hR k r = boundedScatteringTrialRadialApprox hMeas hV hR k 0 := by
  have hZero : (∫ t in 0..r, scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Eventually.of_forall fun t ht ↦ scatteringTrialBernsteinGradient_zero_of_le R _ k ?_
    exact (uIoc_subset_uIcc ht).2.trans (max_le (by positivity) hr)
  simp only [boundedScatteringTrialRadialApprox, hZero, intervalIntegral.integral_same]

theorem eventuallyEq_boundedScatteringTrialRadialApprox_near_zero {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) :
    boundedScatteringTrialRadialApprox hMeas hV hR k =ᶠ[𝓝 0]
      fun _ ↦ boundedScatteringTrialRadialApprox hMeas hV hR k 0 := by
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)] with t ht
  exact boundedScatteringTrialRadialApprox_inner hMeas hV hR k ht.le

theorem boundedScatteringTrialRadialApprox_one_of_ge {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) {r : ℝ} (hr : R ≤ r) :
    boundedScatteringTrialRadialApprox hMeas hV hR k r = 1 := by
  let g := scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k
  have hC : Continuous g := (contDiff_scatteringTrialBernsteinGradient R _ k).continuous
  have hZero : (∫ t in R..r, g t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun t ht ↦ scatteringTrialBernsteinGradient_zero_of_ge R _ k ((uIoc_of_le hr ▸ ht).1.le)
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) 0 R) (hC.intervalIntegrable R r)
  rw [hZero, add_zero] at hInt
  change (boundedScatteringRadialInterior V R 0 + ∫ t in 0..r, g t) /
    (boundedScatteringRadialInterior V R 0 + ∫ t in 0..R, g t) = 1
  rw [← hInt, div_self (boundedScatteringTrialRadialApprox_mass_pos hMeas hV hR k).ne']

theorem boundedScatteringTrialRadialApprox_mem_Icc {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    boundedScatteringTrialRadialApprox hMeas hV hR k r ∈ Icc (0 : ℝ) 1 := by
  by_cases hHi : R ≤ r
  · rw [boundedScatteringTrialRadialApprox_one_of_ge hMeas hV hR k hHi]
    exact ⟨zero_le_one, le_rfl⟩
  · obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialDerivativeData_range hMeas hV hR
    have hg t := (scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k t).1
    have hMass := boundedScatteringTrialRadialApprox_mass_pos hMeas hV hR k
    refine ⟨div_nonneg (add_nonneg (boundedScatteringRadialInterior_origin_pos hMeas hV hR).le
      (intervalIntegral.integral_nonneg_of_forall hr hg)) hMass.le, (div_le_one hMass).2 ?_⟩
    apply add_le_add_right
    exact intervalIntegral.integral_mono_interval le_rfl hr (le_of_not_ge hHi) (Eventually.of_forall hg)
      ((contDiff_scatteringTrialBernsteinGradient R _ k).continuous.intervalIntegrable 0 R)

theorem hasDerivAt_boundedScatteringTrialRadialApprox {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) (r : ℝ) :
    let g := scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k
    HasDerivAt (boundedScatteringTrialRadialApprox hMeas hV hR k)
      (g r / (boundedScatteringRadialInterior V R 0 + ∫ t in 0..R, g t)) r := by
  have hC := (contDiff_scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k).continuous
  exact ((intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 r)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).const_add _).div_const _

theorem contDiff_boundedScatteringTrialRadialApprox {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) :
    ContDiff ℝ smoothOrder (boundedScatteringTrialRadialApprox hMeas hV hR k) := by
  have hDiff : Differentiable ℝ (boundedScatteringTrialRadialApprox hMeas hV hR k) := fun r ↦
    (hasDerivAt_boundedScatteringTrialRadialApprox hMeas hV hR k r).differentiableAt
  apply contDiff_all_iff_nat.2
  intro m
  cases m with
  | zero => exact contDiff_zero.2 hDiff.continuous
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨hDiff, by simp, ?_⟩
    have hD := funext (fun r ↦ (hasDerivAt_boundedScatteringTrialRadialApprox hMeas hV hR k r).deriv)
    rw [hD]
    exact ((contDiff_scatteringTrialBernsteinGradient R _ k).div_const _).of_le (by simp)

theorem contDiff_boundedScatteringTrialRadialApprox_norm {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) :
    ContDiff ℝ smoothOrder (fun x : Position ↦ boundedScatteringTrialRadialApprox hMeas hV hR k ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hEq : (fun x : Position ↦ boundedScatteringTrialRadialApprox hMeas hV hR k ‖x‖) =ᶠ[𝓝 0]
        fun _ ↦ boundedScatteringTrialRadialApprox hMeas hV hR k 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_mem (Iio_mem_nhds
        (show ‖(0 : Position)‖ < 1 / ((k : ℝ) + 1) by simp only [norm_zero]; positivity))] with x hx
      exact boundedScatteringTrialRadialApprox_inner hMeas hV hR k (mem_Iio.mp hx).le
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · exact (contDiff_boundedScatteringTrialRadialApprox hMeas hV hR k).contDiffAt.comp x
      (contDiffAt_id.norm ℝ hx)

/-- A smooth periodic bounded-potential profile using the same outer radius. -/
def boundedScatteringTrialApproxProfile (L : SideLength) {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R)
    (hFits : R < L.val / 2) (k : ℕ) : ScatteringTrialProfile L where
  value := scatteringTrialPeriodicPair L (boundedScatteringTrialRadialApprox hMeas hV hR k)
  even := scatteringTrialPeriodicPair_even L _
  range := scatteringTrialPeriodicPair_mem_Icc L (fun _ hr ↦ boundedScatteringTrialRadialApprox_mem_Icc hMeas hV hR k hr)
  smooth := contDiff_scatteringTrialPeriodicPair_lift L hFits
    (contDiff_boundedScatteringTrialRadialApprox_norm hMeas hV hR k)
    (fun _ hr ↦ boundedScatteringTrialRadialApprox_one_of_ge hMeas hV hR k hr.le)

private theorem tendsto_boundedScatteringTrialRadialApprox_mass {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hCut : R₀ ≤ R) :
    Tendsto (fun k ↦ boundedScatteringRadialInterior V R 0 +
      ∫ t in 0..R, scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k t)
      atTop (𝓝 1) := by
  obtain ⟨_, _, _, _, _, hEnd, _, _⟩ := boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hCut
  have h := (tendsto_boundedScatteringTrialBernsteinGradient_primitive hMeas hV hR ⟨hR.le, le_rfl⟩).const_add
    (boundedScatteringRadialInterior V R 0)
  rwa [hEnd, show boundedScatteringRadialInterior V R 0 + (1 - boundedScatteringRadialInterior V R 0) = 1 by abel] at h

theorem tendsto_boundedScatteringTrialRadialApprox {V : ℝ → ℝ} {C R₀ R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hCut : R₀ ≤ R) (hr : 0 ≤ r) :
    Tendsto (fun k ↦ boundedScatteringTrialRadialApprox hMeas hV hR k r) atTop
      (𝓝 (boundedScatteringRadialCutoff V R r)) := by
  by_cases h : r ≤ R
  · rw [boundedScatteringRadialCutoff, ite_eq_left h]
    have hNum := (tendsto_boundedScatteringTrialBernsteinGradient_primitive hMeas hV hR ⟨hr, h⟩).const_add
      (boundedScatteringRadialInterior V R 0)
    rw [show boundedScatteringRadialInterior V R 0 +
      (boundedScatteringRadialInterior V R r - boundedScatteringRadialInterior V R 0) =
        boundedScatteringRadialInterior V R r by abel] at hNum
    have hMass := tendsto_boundedScatteringTrialRadialApprox_mass hMeas hV hR hR₀ hSupp hCut
    simpa only [boundedScatteringTrialRadialApprox, Pi.div_def, div_one] using hNum.div hMass one_ne_zero
  · simp only [boundedScatteringRadialCutoff_eq_one (lt_of_not_ge h),
      boundedScatteringTrialRadialApprox_one_of_ge hMeas hV hR _ (le_of_not_ge h)]
    exact tendsto_const_nhds

theorem tendsto_deriv_boundedScatteringTrialRadialApprox {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hCut : R₀ ≤ R) (r : ℝ) :
    Tendsto (fun k ↦ deriv (boundedScatteringTrialRadialApprox hMeas hV hR k) r) atTop
      (𝓝 (scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior V R) r)) := by
  simp_rw [(hasDerivAt_boundedScatteringTrialRadialApprox hMeas hV hR _ r).deriv]
  by_cases hr : r ∈ Ioo (0 : ℝ) R
  · have hMass := tendsto_boundedScatteringTrialRadialApprox_mass hMeas hV hR hR₀ hSupp hCut
    have h := (tendsto_boundedScatteringTrialBernsteinGradient hMeas hV hR hr).div hMass one_ne_zero
    have hPos := boundedScatteringRadialDerivative_nonneg hMeas hV hR (Ioo_subset_Icc_self hr)
    rw [boundedScatteringRadialDerivative, ite_eq_left hr.1] at hPos
    rw [scatteringTrialRadialGradient, indicator_of_mem hr, abs_of_nonneg hPos]
    simpa only [Pi.div_def, div_one, boundedScatteringRadialDerivative, ite_eq_left hr.1] using h
  · rw [scatteringTrialRadialGradient, indicator_of_notMem hr]
    have hBounds : r ≤ 0 ∨ R ≤ r := by simpa only [mem_Ioo, not_and_or, not_lt] using hr
    have hZero (k : ℕ) : scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k r = 0 :=
      hBounds.elim (fun h ↦ scatteringTrialBernsteinGradient_zero_of_le R _ k (h.trans (by positivity)))
        (scatteringTrialBernsteinGradient_zero_of_ge R _ k)
    simp only [hZero, zero_div]
    exact tendsto_const_nhds

theorem boundedScatteringTrialRadialApprox_deriv_nonneg {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (k : ℕ) (r : ℝ) :
    0 ≤ deriv (boundedScatteringTrialRadialApprox hMeas hV hR k) r := by
  obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialDerivativeData_range hMeas hV hR
  rw [(hasDerivAt_boundedScatteringTrialRadialApprox hMeas hV hR k r).deriv]
  exact div_nonneg (scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k r).1
    (boundedScatteringTrialRadialApprox_mass_pos hMeas hV hR k).le

theorem exists_boundedScatteringTrialRadialApprox_deriv_bound {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k r, ‖deriv (boundedScatteringTrialRadialApprox hMeas hV hR k) r‖ ≤ B := by
  obtain ⟨B, hB₀, hB⟩ := exists_boundedScatteringTrialDerivativeData_range hMeas hV hR
  let D := boundedScatteringRadialInterior V R 0
  have hD : 0 < D := boundedScatteringRadialInterior_origin_pos hMeas hV hR
  refine ⟨B / D, div_nonneg hB₀ hD.le, fun k r ↦ ?_⟩
  rw [Real.norm_of_nonneg (boundedScatteringTrialRadialApprox_deriv_nonneg hMeas hV hR k r),
    (hasDerivAt_boundedScatteringTrialRadialApprox hMeas hV hR k r).deriv]
  have hInt : 0 ≤ ∫ t in 0..R, scatteringTrialBernsteinGradient R (boundedScatteringTrialDerivativeData hMeas hV hR) k t :=
    intervalIntegral.integral_nonneg_of_forall hR.le (fun t ↦ (scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k t).1)
  exact (div_le_div_of_nonneg_right (scatteringTrialBernsteinGradient_mem_Icc hR hB₀ _ hB k r).2
    (boundedScatteringTrialRadialApprox_mass_pos hMeas hV hR k).le).trans
    (div_le_div_of_nonneg_left hB₀ hD (le_add_of_nonneg_right hInt))

theorem boundedScatteringTrialApprox_periodicGradient (L : SideLength) {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R)
    (hFits : R < L.val / 2) (k : ℕ) (x : Torus L) :
    scatteringTrialPeriodicGradient L (boundedScatteringTrialRadialApprox hMeas hV hR k) x =
      deriv (boundedScatteringTrialRadialApprox hMeas hV hR k) (torusDistance L x 0) := by
  let f := boundedScatteringTrialRadialApprox hMeas hV hR k
  have hCore : f =ᶠ[𝓝 0] fun _ ↦ f 0 := eventuallyEq_boundedScatteringTrialRadialApprox_near_zero hMeas hV hR k
  rw [scatteringTrialPeriodicGradient_eq_abs_deriv_of_constant_ends L hFits
    ((contDiff_boundedScatteringTrialRadialApprox hMeas hV hR k).differentiable (by simp)) hCore
      (fun _ ht ↦ boundedScatteringTrialRadialApprox_one_of_ge hMeas hV hR k ht.le),
    abs_of_nonneg (boundedScatteringTrialRadialApprox_deriv_nonneg hMeas hV hR k _)]

theorem ae_tendsto_boundedScatteringTrialApprox_periodicGradient (L : SideLength)
    {V : ℝ → ℝ} {C R₀ R : ℝ} (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ t, R₀ < t → V t = 0) (hCut : R₀ ≤ R) (hFits : R < L.val / 2) :
    ∀ᵐ x : Torus L, Tendsto (fun k ↦ scatteringTrialPeriodicGradient L
      (boundedScatteringTrialRadialApprox hMeas hV (hR₀.trans_le hCut) k) x) atTop
      (𝓝 (scatteringTrialPeriodicGradient L (boundedScatteringRadialCutoff V R) x)) := by
  filter_upwards [ae_boundedScatteringTrial_periodicGradient L hMeas hV hR₀ hCut hFits] with x hx
  simp only [boundedScatteringTrialApprox_periodicGradient L hMeas hV _ hFits, hx]
  exact tendsto_deriv_boundedScatteringTrialRadialApprox hMeas hV _ hR₀ hSupp hCut _

end
end BoseEinstein

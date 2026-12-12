import BoseEinstein.ScatteringTrialCutoffProfiles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth radial hard-sphere scattering trials

Cut off the derivative at the two ends of the scattering annulus, then
integrate and normalize. The smoothed factor vanishes on a shrinking
strict enlargement of the core and keeps the outer cutoff. Normalization
approaches one and the derivative remains uniformly bounded.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def hardSphereTrialCoreMargin (a R : ℝ) : ℝ := max 0 ((R - a) / 4)

/-- The inner radius on which the smoothed factor vanishes. -/
def hardSphereTrialApproxCoreRadius (a R : ℝ) (k : ℕ) : ℝ :=
  a + hardSphereTrialCoreMargin a R / ((k : ℝ) + 1)

theorem lt_hardSphereTrialApproxCoreRadius {a R : ℝ} (haR : a < R) (k : ℕ) :
    a < hardSphereTrialApproxCoreRadius a R k := by
  have hM : 0 < hardSphereTrialCoreMargin a R := (div_pos (sub_pos.2 haR) (by norm_num)).trans_le (le_max_right _ _)
  exact lt_add_of_pos_right _ (div_pos hM (by positivity))

/-- Smooth tapers of the derivative at both annulus boundaries. -/
def hardSphereTrialGradientApprox (a R : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((k : ℝ) + 1) * (r - a) - hardSphereTrialCoreMargin a R) *
    Real.smoothTransition (((k : ℝ) + 1) * (R - r)) * ((a / r ^ 2) / (1 - a / R))

theorem hardSphereTrialGradientApprox_zero_of_le {a R r : ℝ} (k : ℕ) (hr : r ≤ a) :
    hardSphereTrialGradientApprox a R k r = 0 := by
  have hM : 0 ≤ hardSphereTrialCoreMargin a R := le_max_left _ _
  rw [hardSphereTrialGradientApprox, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.2 ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hr)).trans hM)), zero_mul, zero_mul]

private theorem hardSphereTrialGradientApprox_zero_of_le_approxCore {a R r : ℝ} (k : ℕ)
    (hr : r ≤ hardSphereTrialApproxCoreRadius a R k) : hardSphereTrialGradientApprox a R k r = 0 := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have h : ((k : ℝ) + 1) * (r - a) ≤ hardSphereTrialCoreMargin a R := by
    rw [hardSphereTrialApproxCoreRadius] at hr
    rw [mul_comm]
    exact (le_div_iff₀ hk).1 (sub_le_iff_le_add'.2 hr)
  rw [hardSphereTrialGradientApprox, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), zero_mul, zero_mul]

theorem hardSphereTrialGradientApprox_zero_of_ge {a R r : ℝ} (k : ℕ) (hr : R ≤ r) :
    hardSphereTrialGradientApprox a R k r = 0 := by
  rw [hardSphereTrialGradientApprox, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hr)), mul_zero, zero_mul]

theorem contDiff_hardSphereTrialGradientApprox {a R : ℝ} (ha : 0 < a) (k : ℕ) :
    ContDiff ℝ smoothOrder (hardSphereTrialGradientApprox a R k) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have hEq : hardSphereTrialGradientApprox a R k =ᶠ[𝓝 0] (fun _ ↦ 0) := by
      filter_upwards [Iio_mem_nhds ha] with t ht
      exact hardSphereTrialGradientApprox_zero_of_le k ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · have h₁ : ContDiff ℝ smoothOrder (fun t : ℝ ↦
        Real.smoothTransition (((k : ℝ) + 1) * (t - a) - hardSphereTrialCoreMargin a R)) := by
      fun_prop
    have h₂ : ContDiff ℝ smoothOrder (fun t : ℝ ↦ Real.smoothTransition (((k : ℝ) + 1) * (R - t))) := by
      fun_prop
    have hPow : ContDiffAt ℝ smoothOrder (fun t : ℝ ↦ t ^ 2) r := by fun_prop
    exact (h₁.mul h₂).contDiffAt.mul ((contDiffAt_const.div hPow (pow_ne_zero 2 hr)).div_const _)

private theorem hardSphereTrial_den_pos {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    0 < 1 - a / R := sub_pos.2 ((div_lt_one (ha.trans haR)).2 haR)

theorem hardSphereTrialGradientApprox_nonneg {a R : ℝ} (ha : 0 < a) (haR : a < R) (k : ℕ) (r : ℝ) :
    0 ≤ hardSphereTrialGradientApprox a R k r := by
  unfold hardSphereTrialGradientApprox
  exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (div_nonneg (div_nonneg ha.le (sq_nonneg _)) (hardSphereTrial_den_pos ha haR).le)

theorem hardSphereTrialGradientApprox_le {a R : ℝ} (ha : 0 < a) (haR : a < R) (k : ℕ) (r : ℝ) :
    hardSphereTrialGradientApprox a R k r ≤
      scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r := by
  by_cases hlo : r ≤ a
  · rw [hardSphereTrialGradientApprox_zero_of_le k hlo]
    exact scatteringTrialRadialGradient_nonneg _ _ _ _
  · by_cases hhi : R ≤ r
    · rw [hardSphereTrialGradientApprox_zero_of_ge k hhi]
      exact scatteringTrialRadialGradient_nonneg _ _ _ _
    · have hr : r ∈ Ioo a R := ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩
      have h₀ := div_nonneg (div_nonneg ha.le (sq_nonneg r)) (hardSphereTrial_den_pos ha haR).le
      rw [scatteringTrialRadialGradient, indicator_of_mem hr,
        (hasDerivAt_hardSphereRadialExterior a R (ha.trans hr.1).ne').deriv, abs_of_nonneg h₀]
      unfold hardSphereTrialGradientApprox
      refine mul_le_of_le_one_left h₀ ?_
      exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)

theorem eventuallyEq_hardSphereTrialGradientApprox {a R : ℝ} (ha : 0 < a) (haR : a < R) (r : ℝ) :
    (fun k ↦ hardSphereTrialGradientApprox a R k r) =ᶠ[atTop]
      fun _ ↦ scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r := by
  by_cases hr : r ∈ Ioo a R
  · have h₁ : ∀ᶠ k : ℕ in atTop, 1 ≤ ((k : ℝ) + 1) * (r - a) - hardSphereTrialCoreMargin a R := by
      obtain ⟨k, hk⟩ := exists_nat_ge ((1 + hardSphereTrialCoreMargin a R) / (r - a))
      filter_upwards [eventually_ge_atTop k] with n hn
      have h' : (1 + hardSphereTrialCoreMargin a R) / (r - a) ≤ (n : ℝ) + 1 :=
        hk.trans ((Nat.cast_le.mpr hn).trans (by linarith))
      exact le_sub_iff_add_le.2 ((div_le_iff₀ (sub_pos.2 hr.1)).1 h')
    have h₂ : ∀ᶠ k : ℕ in atTop, 1 ≤ ((k : ℝ) + 1) * (R - r) := by
      obtain ⟨k, hk⟩ := exists_nat_ge ((R - r)⁻¹)
      filter_upwards [eventually_ge_atTop k] with n hn
      have h' : (R - r)⁻¹ ≤ (n : ℝ) + 1 := hk.trans ((Nat.cast_le.mpr hn).trans (by linarith))
      simpa only [one_div] using (div_le_iff₀ (sub_pos.2 hr.2)).1 (by simpa only [one_div] using h')
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    rw [hardSphereTrialGradientApprox, Real.smoothTransition.one_of_one_le hk₁,
      Real.smoothTransition.one_of_one_le hk₂, one_mul, one_mul, scatteringTrialRadialGradient,
      indicator_of_mem hr, (hasDerivAt_hardSphereRadialExterior a R (ha.trans hr.1).ne').deriv,
      abs_of_nonneg (div_nonneg (div_nonneg ha.le (sq_nonneg r)) (hardSphereTrial_den_pos ha haR).le)]
  · have h : r ≤ a ∨ R ≤ r := by simpa only [mem_Ioo, not_and_or, not_lt] using hr
    apply Eventually.of_forall
    intro k
    rw [scatteringTrialRadialGradient, indicator_of_notMem hr]
    exact h.elim (hardSphereTrialGradientApprox_zero_of_le k) (hardSphereTrialGradientApprox_zero_of_ge k)

/-- The normalized primitive equals zero on the core and one outside
the cutoff, and has nonnegative radial derivative. -/
def hardSphereTrialRadialApprox (a R : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (∫ t in a..r, hardSphereTrialGradientApprox a R k t) /
    ∫ t in a..R, hardSphereTrialGradientApprox a R k t

theorem hardSphereTrialGradientApprox_mass_pos {a R : ℝ} (ha : 0 < a) (haR : a < R) (k : ℕ) :
    0 < ∫ t in a..R, hardSphereTrialGradientApprox a R k t := by
  refine intervalIntegral.integral_pos haR (contDiff_hardSphereTrialGradientApprox ha k).continuous.continuousOn
    (fun r _ ↦ hardSphereTrialGradientApprox_nonneg ha haR k r) ?_
  let r := (a + R) / 2
  have hr : r ∈ Ioo a R := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  refine ⟨r, Ioo_subset_Icc_self hr, ?_⟩
  have hInner : 0 < ((k : ℝ) + 1) * (r - a) - hardSphereTrialCoreMargin a R := by
    have h : r - a ≤ ((k : ℝ) + 1) * (r - a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := (1 : ℝ)) (Nat.cast_nonneg k))
        (sub_nonneg.2 hr.1.le)
    rw [hardSphereTrialCoreMargin, max_eq_right (div_nonneg (sub_nonneg.2 haR.le) (by norm_num))]
    dsimp only [r] at h ⊢
    linarith
  exact mul_pos (mul_pos (Real.smoothTransition.pos_of_pos hInner)
    (Real.smoothTransition.pos_of_pos (mul_pos (by positivity) (sub_pos.2 hr.2))))
    (div_pos (div_pos ha (sq_pos_of_pos (ha.trans hr.1))) (hardSphereTrial_den_pos ha haR))

theorem hardSphereTrialRadialApprox_zero_of_le {a R r : ℝ} (k : ℕ) (hr : r ≤ a) :
    hardSphereTrialRadialApprox a R k r = 0 := by
  have h : (∫ t in a..r, hardSphereTrialGradientApprox a R k t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun t ht ↦ hardSphereTrialGradientApprox_zero_of_le k ((uIoc_of_ge hr ▸ ht).2)
  rw [hardSphereTrialRadialApprox, h, zero_div]

/-- The approximating factor has a strict hard-core margin at each index. -/
theorem hardSphereTrialRadialApprox_zero_of_le_approxCore {a R r : ℝ} (haR : a < R) (k : ℕ)
    (hr : r ≤ hardSphereTrialApproxCoreRadius a R k) : hardSphereTrialRadialApprox a R k r = 0 := by
  have h : (∫ t in a..r, hardSphereTrialGradientApprox a R k t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun t ht ↦ hardSphereTrialGradientApprox_zero_of_le_approxCore k
      (ht.2.trans (max_le (lt_hardSphereTrialApproxCoreRadius haR k).le hr))
  rw [hardSphereTrialRadialApprox, h, zero_div]

theorem hardSphereTrialRadialApprox_one_of_ge {a R r : ℝ} (ha : 0 < a) (haR : a < R) (k : ℕ) (hr : R ≤ r) :
    hardSphereTrialRadialApprox a R k r = 1 := by
  let h := hardSphereTrialGradientApprox a R k
  have hC : Continuous h := (contDiff_hardSphereTrialGradientApprox ha k).continuous
  have hZero : (∫ t in R..r, h t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun t ht ↦ hardSphereTrialGradientApprox_zero_of_ge k ((uIoc_of_le hr ▸ ht).1.le)
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) a R) (hC.intervalIntegrable R r)
  rw [hZero, add_zero] at hSplit
  unfold hardSphereTrialRadialApprox
  rw [← hSplit, div_self (hardSphereTrialGradientApprox_mass_pos ha haR k).ne']

theorem hardSphereTrialRadialApprox_mem_Icc {a R : ℝ} (ha : 0 < a) (haR : a < R) (k : ℕ) (r : ℝ) :
    hardSphereTrialRadialApprox a R k r ∈ Icc (0 : ℝ) 1 := by
  by_cases hlo : r ≤ a
  · rw [hardSphereTrialRadialApprox_zero_of_le k hlo]
    exact ⟨le_rfl, zero_le_one⟩
  · by_cases hhi : R ≤ r
    · rw [hardSphereTrialRadialApprox_one_of_ge ha haR k hhi]
      exact ⟨zero_le_one, le_rfl⟩
    · have hPos := hardSphereTrialGradientApprox_mass_pos ha haR k
      unfold hardSphereTrialRadialApprox
      refine ⟨div_nonneg (intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hlo)
        (hardSphereTrialGradientApprox_nonneg ha haR k)) hPos.le, (div_le_one hPos).2 ?_⟩
      exact intervalIntegral.integral_mono_interval le_rfl (le_of_not_ge hlo) (le_of_not_ge hhi)
        (Eventually.of_forall (hardSphereTrialGradientApprox_nonneg ha haR k))
        ((contDiff_hardSphereTrialGradientApprox ha k).continuous.intervalIntegrable a R)

theorem hasDerivAt_hardSphereTrialRadialApprox {a R : ℝ} (ha : 0 < a) (k : ℕ) (r : ℝ) :
    HasDerivAt (hardSphereTrialRadialApprox a R k)
      (hardSphereTrialGradientApprox a R k r / ∫ t in a..R, hardSphereTrialGradientApprox a R k t) r := by
  have h := (contDiff_hardSphereTrialGradientApprox (R := R) ha k).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).div_const _

theorem contDiff_hardSphereTrialRadialApprox {a R : ℝ} (ha : 0 < a) (k : ℕ) :
    ContDiff ℝ smoothOrder (hardSphereTrialRadialApprox a R k) := by
  have hDiff : Differentiable ℝ (hardSphereTrialRadialApprox a R k) := fun r ↦
    (hasDerivAt_hardSphereTrialRadialApprox ha k r).differentiableAt
  apply contDiff_all_iff_nat.2
  intro n
  cases n with
  | zero => exact contDiff_zero.2 hDiff.continuous
  | succ n =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨hDiff, by simp, ?_⟩
    have hDeriv := funext (fun r ↦ (hasDerivAt_hardSphereTrialRadialApprox (R := R) ha k r).deriv)
    rw [hDeriv]
    exact ((contDiff_hardSphereTrialGradientApprox ha k).div_const _).of_le (by simp)

private theorem hardSphereTrial_annulus_integral {a R r : ℝ} (ha : 0 < a) (har : a ≤ r) (hrR : r ≤ R)
    (haR : a < R) :
    (∫ t in a..r, scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) t) =
      hardSphereRadialExterior a R r := by
  let f := hardSphereRadialExterior a R
  let g (t : ℝ) := (a / t ^ 2) / (1 - a / R)
  have hEq (t : ℝ) (ht : t ∈ Ioo a r) : scatteringTrialRadialGradient a R f t = g t := by
    rw [scatteringTrialRadialGradient, indicator_of_mem (show t ∈ Ioo a R from ⟨ht.1, ht.2.trans_le hrR⟩),
      show deriv f t = g t from (hasDerivAt_hardSphereRadialExterior a R (ha.trans ht.1).ne').deriv,
      abs_of_nonneg (div_nonneg (div_nonneg ha.le (sq_nonneg t)) (hardSphereTrial_den_pos ha haR).le)]
  have hDeriv (t : ℝ) (ht : t ∈ uIcc a r) : HasDerivAt f (g t) t :=
    hasDerivAt_hardSphereRadialExterior a R (ha.trans_le ((uIcc_of_le har ▸ ht).1)).ne'
  calc
    _ = ∫ t in a..r, g t := by
      simp_rw [intervalIntegral.integral_of_le har, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hEq
    _ = f r - f a := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (by
      have hp : ContinuousOn (fun t : ℝ ↦ t ^ 2) (uIcc a r) := (continuous_id.pow 2).continuousOn
      exact (((continuousOn_const.div hp) fun t ht ↦ pow_ne_zero _
        (ha.trans_le ((uIcc_of_le har ▸ ht).1)).ne').div_const _).intervalIntegrable)
    _ = _ := by rw [show f a = 0 from hardSphereRadialExterior_at_core ha, sub_zero]

private theorem tendsto_hardSphereTrialGradientApprox_primitive {a R r : ℝ}
    (ha : 0 < a) (haR : a < R) (hr : r ∈ Icc a R) :
    Tendsto (fun k ↦ ∫ t in a..r, hardSphereTrialGradientApprox a R k t) atTop
      (𝓝 (hardSphereRadialExterior a R r)) := by
  rw [← hardSphereTrial_annulus_integral ha hr.1 hr.2 haR]
  simp_rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  let g (t : ℝ) := (a / t ^ 2) / (1 - a / R)
  refine tendsto_integral_of_dominated_convergence g
    (fun k ↦ (contDiff_hardSphereTrialGradientApprox ha k).continuous.aestronglyMeasurable) ?_ ?_ ?_
  · have hp : ContinuousOn (fun t : ℝ ↦ t ^ 2) (uIcc a r) := (continuous_id.pow 2).continuousOn
    have h : IntervalIntegrable g volume a r := (((continuousOn_const.div hp) fun t ht ↦ pow_ne_zero _
      (ha.trans_le ((uIcc_of_le hr.1 ▸ ht).1)).ne').div_const _).intervalIntegrable
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).1 h
  · intro k
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have htr : t ∈ Ioo a R := ⟨ht.1, ht.2.trans_le hr.2⟩
    have hg : 0 ≤ g t := div_nonneg (div_nonneg ha.le (sq_nonneg _)) (hardSphereTrial_den_pos ha haR).le
    have hBound := hardSphereTrialGradientApprox_le ha haR k t
    rw [scatteringTrialRadialGradient, indicator_of_mem htr,
      (hasDerivAt_hardSphereRadialExterior a R (ha.trans ht.1).ne').deriv,
      abs_of_nonneg hg] at hBound
    rw [Real.norm_eq_abs, abs_of_nonneg (hardSphereTrialGradientApprox_nonneg ha haR k t)]
    exact hBound
  · exact Eventually.of_forall fun t ↦ (tendsto_const_nhds (x := scatteringTrialRadialGradient a R
        (hardSphereRadialExterior a R) t)).congr' (eventuallyEq_hardSphereTrialGradientApprox ha haR t).symm

/-- The unnormalized smooth derivative has mass converging to one. -/
theorem tendsto_hardSphereTrialGradientApprox_mass {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    Tendsto (fun k ↦ ∫ t in a..R, hardSphereTrialGradientApprox a R k t) atTop (𝓝 1) := by
  rw [← hardSphereRadialExterior_at_outerRadius ha haR]
  exact tendsto_hardSphereTrialGradientApprox_primitive ha haR ⟨haR.le, le_rfl⟩

/-- The normalized factors converge pointwise at every radius,
including the core and cutoff. -/
theorem tendsto_hardSphereTrialRadialApprox {a R : ℝ} (ha : 0 < a) (haR : a < R) (r : ℝ) :
    Tendsto (fun k ↦ hardSphereTrialRadialApprox a R k r) atTop (𝓝 (hardSphereScatteringProfile a R r)) := by
  by_cases hlo : r ≤ a
  · simp only [hardSphereTrialRadialApprox_zero_of_le _ hlo, hardSphereScatteringProfile_eq_zero_of_le hlo]
    exact tendsto_const_nhds
  · by_cases hhi : R < r
    · simp only [hardSphereTrialRadialApprox_one_of_ge ha haR _ hhi.le,
        hardSphereScatteringProfile_eq_one_of_outer_lt haR.le hhi]
      exact tendsto_const_nhds
    · have hr : r ∈ Icc a R := ⟨le_of_not_ge hlo, le_of_not_gt hhi⟩
      rw [hardSphereScatteringProfile_eq_exterior ha hr]
      simpa only [hardSphereTrialRadialApprox, div_one, Pi.div_def] using
        (tendsto_hardSphereTrialGradientApprox_primitive ha haR hr).div
          (tendsto_hardSphereTrialGradientApprox_mass ha haR) one_ne_zero

/-- The smoothed radial derivatives converge to the indicator-extended
annulus derivative at every radius. -/
theorem tendsto_deriv_hardSphereTrialRadialApprox {a R : ℝ} (ha : 0 < a) (haR : a < R) (r : ℝ) :
    Tendsto (fun k ↦ deriv (hardSphereTrialRadialApprox a R k) r) atTop
      (𝓝 (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r)) := by
  simp_rw [(hasDerivAt_hardSphereTrialRadialApprox ha _ r).deriv]
  have h := (tendsto_const_nhds (x := scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r)).congr'
    (eventuallyEq_hardSphereTrialGradientApprox ha haR r).symm
  simpa only [div_one, Pi.div_def] using h.div (tendsto_hardSphereTrialGradientApprox_mass ha haR) one_ne_zero

/-- For sufficiently large indices the smoothed gradients are dominated
by twice the exact annulus gradient. The index is uniform in the radius. -/
theorem eventually_deriv_hardSphereTrialRadialApprox_le {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    ∀ᶠ k in atTop, ∀ r, |deriv (hardSphereTrialRadialApprox a R k) r| ≤
      2 * scatteringTrialRadialGradient a R (hardSphereRadialExterior a R) r := by
  filter_upwards [(tendsto_hardSphereTrialGradientApprox_mass ha haR).eventually
    (eventually_gt_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with k h
  intro r
  have hPos := hardSphereTrialGradientApprox_mass_pos ha haR k
  have hn := hardSphereTrialGradientApprox_nonneg ha haR k r
  rw [(hasDerivAt_hardSphereTrialRadialApprox ha k r).deriv, abs_of_nonneg (div_nonneg hn hPos.le)]
  apply (div_le_iff₀ hPos).2
  apply (hardSphereTrialGradientApprox_le ha haR k r).trans
  have hg := scatteringTrialRadialGradient_nonneg a R (hardSphereRadialExterior a R) r
  nlinarith only [mul_nonneg hg (sub_nonneg.2 h.le)]

end
end BoseEinstein

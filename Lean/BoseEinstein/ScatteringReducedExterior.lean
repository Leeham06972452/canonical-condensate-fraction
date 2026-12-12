import BoseEinstein.ScatteringVolterraEquation

/-!
# Exterior behavior of the regular reduced wave

The integrated reduced potential is nondecreasing and becomes
constant outside its range. This identifies the exterior affine
wave and defines its scattering length.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

theorem intervalIntegrable_scatteringReducedPotential {q : ℝ → ℝ} {C s t : ℝ}
    (hq : Measurable q) (hB : ∀ r, q r ∈ Icc (0 : ℝ) C) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r ↦ q r * scatteringReducedSolution q r) volume s t := by
  apply intervalIntegrable_iff.2
  rw [uIoc_of_le hst]
  exact (integrableOn_scatteringReducedPotential hq hB).mono_set
    (fun r hr ↦ ⟨hs.trans hr.1.le, hr.2⟩)

private theorem intervalIntegrable_scatteringReducedPrimitive {q : ℝ → ℝ} {C s t : ℝ}
    (hq : Measurable q) (hB : ∀ r, q r ∈ Icc (0 : ℝ) C) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (scatteringReducedPrimitive q) volume s t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst]
  exact (continuousOn_scatteringReducedPrimitive hq hB (hs.trans hst)).mono (Icc_subset_Icc_left hs)

theorem scatteringReducedPrimitive_nonneg {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    0 ≤ scatteringReducedPrimitive q r := by
  exact intervalIntegral.integral_nonneg hr (fun t ht ↦
    mul_nonneg (hB t).1 (ht.1.trans (scatteringReducedSolution_bounds hq hB ht.1).1))

theorem scatteringReducedPrimitive_monotoneOn {q : ℝ → ℝ} {C : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) :
    MonotoneOn (scatteringReducedPrimitive q) (Ici 0) := by
  intro s hs t _ hst
  have hI := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scatteringReducedPotential hq hB le_rfl hs)
    (intervalIntegrable_scatteringReducedPotential hq hB hs hst)
  have hPos := intervalIntegral.integral_nonneg (μ := volume) (f := fun r ↦ q r * scatteringReducedSolution q r) hst
    (fun r hr ↦ mul_nonneg (hB r).1 ((hs.trans hr.1).trans
      (scatteringReducedSolution_bounds hq hB (hs.trans hr.1)).1))
  change scatteringReducedPrimitive q s + ∫ r in s..t, q r * scatteringReducedSolution q r =
    scatteringReducedPrimitive q t at hI
  linarith only [hI, hPos]

theorem scatteringReducedSolution_le_mul_slope {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    scatteringReducedSolution q r ≤ r * (1 + scatteringReducedPrimitive q r) := by
  have h := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_scatteringReducedPrimitive hq hB le_rfl hr)
    (intervalIntegrable_const (c := scatteringReducedPrimitive q r))
    (fun t ht ↦ scatteringReducedPrimitive_monotoneOn hq hB ht.1 hr ht.2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [scatteringReducedSolution_eq_integral hq hB hr]
  linarith only [h]

theorem scatteringReducedPrimitive_le {q : ℝ → ℝ} {C R r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C)
    (hr : 0 ≤ r) (hR : r ≤ R) :
    scatteringReducedPrimitive q r ≤ (C * Real.exp (C * R ^ 2)) * (r ^ 2 / 2) := by
  have hC : 0 ≤ C := (hB 0).1.trans (hB 0).2
  let D := C * Real.exp (C * R ^ 2)
  have hD : Continuous (fun t : ℝ ↦ D * t) := continuous_const.mul continuous_id
  calc
    _ ≤ ∫ t in 0..r, D * t := by
      apply intervalIntegral.integral_mono_on hr
        (intervalIntegrable_scatteringReducedPotential hq hB le_rfl hr) (hD.intervalIntegrable _ _)
      intro t ht
      have hb := scatteringReducedSolution_bounds hq hB ht.1
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 (ht.2.trans hR) 2) hC)
      calc
        _ ≤ C * (t * Real.exp (C * t ^ 2)) := mul_le_mul (hB t).2 hb.2 (ht.1.trans hb.1) hC
        _ ≤ C * (t * Real.exp (C * R ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp ht.1) hC
        _ = D * t := by dsimp only [D]; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- The scattering length read from the range, the reduced wave there
and its positive exterior slope. -/
def scatteringLengthOfReducedSolution (q : ℝ → ℝ) (R₀ : ℝ) : ℝ :=
  R₀ - scatteringReducedSolution q R₀ / (1 + scatteringReducedPrimitive q R₀)

theorem scatteringLengthOfReducedSolution_nonneg_lt {q : ℝ → ℝ} {C R₀ : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR₀ : 0 < R₀) :
    0 ≤ scatteringLengthOfReducedSolution q R₀ ∧ scatteringLengthOfReducedSolution q R₀ < R₀ := by
  have hSlope : 0 < 1 + scatteringReducedPrimitive q R₀ := by
    linarith [scatteringReducedPrimitive_nonneg hq hB hR₀.le]
  exact ⟨sub_nonneg.2 ((div_le_iff₀ hSlope).2 (scatteringReducedSolution_le_mul_slope hq hB hR₀.le)),
    sub_lt_self _ (div_pos (hR₀.trans_le (scatteringReducedSolution_bounds hq hB hR₀.le).1) hSlope)⟩

theorem scatteringReducedPrimitive_eq_of_outside {q : ℝ → ℝ} {C R₀ r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR₀ : 0 ≤ R₀)
    (hSupp : ∀ t, R₀ < t → q t = 0) (hr : R₀ ≤ r) :
    scatteringReducedPrimitive q r = scatteringReducedPrimitive q R₀ := by
  change (∫ t in 0..r, q t * scatteringReducedSolution q t) = ∫ t in 0..R₀, q t * scatteringReducedSolution q t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scatteringReducedPotential hq hB le_rfl hR₀)
    (intervalIntegrable_scatteringReducedPotential hq hB hR₀ hr)]
  have hZero : (∫ t in R₀..r, q t * scatteringReducedSolution q t) = 0 := by
    rw [intervalIntegral.integral_of_le hr]
    calc
      _ = ∫ t in Ioc R₀ r, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc
        (fun t ht ↦ by rw [hSupp t ht.1, zero_mul])
      _ = 0 := by simp
  rw [hZero, add_zero]

/-- Beyond the potential range the reduced wave is a positive multiple
of the radius minus the scattering length. -/
theorem scatteringReducedSolution_eq_exterior {q : ℝ → ℝ} {C R₀ r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR₀ : 0 ≤ R₀)
    (hSupp : ∀ t, R₀ < t → q t = 0) (hr : R₀ ≤ r) :
    scatteringReducedSolution q r =
      (1 + scatteringReducedPrimitive q R₀) * (r - scatteringLengthOfReducedSolution q R₀) := by
  have hSlope : 0 < 1 + scatteringReducedPrimitive q R₀ := by
    linarith [scatteringReducedPrimitive_nonneg hq hB hR₀]
  have hConst : (∫ t in R₀..r, scatteringReducedPrimitive q t) =
      (r - R₀) * scatteringReducedPrimitive q R₀ := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact scatteringReducedPrimitive_eq_of_outside hq hB hR₀ hSupp ht.1
  rw [scatteringReducedSolution_eq_integral hq hB (hR₀.trans hr),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_scatteringReducedPrimitive hq hB le_rfl hR₀)
      (intervalIntegrable_scatteringReducedPrimitive hq hB hR₀ hr),
    hConst, scatteringLengthOfReducedSolution, scatteringReducedSolution_eq_integral hq hB hR₀]
  field_simp [hSlope.ne']
  ring

theorem absolutelyContinuous_scatteringReducedSolution {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (scatteringReducedSolution q) 0 R := by
  have hIdC : ContDiff ℝ 1 (fun t : ℝ ↦ t) := contDiff_id
  have hId : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 R :=
    hIdC.contDiffOn.absolutelyContinuousOnInterval
  have hI := intervalIntegrable_scatteringReducedPrimitive hq hB le_rfl hR
  have hAC := hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  refine (hId.add hAC).congr fun t ht ↦ ?_
  rw [uIcc_of_le hR] at ht
  exact (scatteringReducedSolution_eq_integral hq hB ht.1).symm

end
end BoseEinstein

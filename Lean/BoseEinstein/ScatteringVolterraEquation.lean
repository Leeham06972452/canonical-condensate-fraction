import BoseEinstein.ScatteringVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The integral and differential equations of the reduced radial wave

The uniformly summable Volterra series solves the double-integral
equation. The reduced wave is differentiable on the positive radial
axis, with an absolutely continuous first derivative on compact
radial intervals.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The integrated potential term in the first derivative of the
regular reduced radial wave. -/
def scatteringReducedPrimitive (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in 0..r, q t * scatteringReducedSolution q t

private theorem intervalIntegral_tsum_of_uniform_bound {f : ℕ → ℝ → ℝ} {v : ℕ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hInt : ∀ n, IntervalIntegrable (f n) volume 0 R) (hSum : Summable v)
    (hBound : ∀ n t, t ∈ Icc 0 R → ‖f n t‖ ≤ v n) :
    (∫ t in 0..R, ∑' n, f n t) = ∑' n, ∫ t in 0..R, f n t := by
  have hN (n : ℕ) : (∫ t in Ioc 0 R, ‖f n t‖) ≤ R * v n := by
    rw [← intervalIntegral.integral_of_le hR]
    calc
      _ ≤ ∫ t in 0..R, v n := intervalIntegral.integral_mono_on hR
        (hInt n).norm intervalIntegrable_const (hBound n)
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hS : Summable (fun n ↦ ∫ t in Ioc 0 R, ‖f n t‖) :=
    (hSum.mul_left R).of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hN
  simp_rw [intervalIntegral.integral_of_le hR]
  exact (hasSum_integral_of_summable_integral_norm (fun n ↦ (hInt n).1) hS).tsum_eq.symm

private theorem scatteringReducedPrimitive_eq_tsum {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    scatteringReducedPrimitive q r = ∑' n, ∫ t in 0..r, q t * scatteringReducedTerm q n t := by
  have hC := (hB 0).1.trans (hB 0).2
  have hNorm (t : ℝ) : ‖q t‖ ≤ C := by
    rw [Real.norm_of_nonneg (hB t).1]
    exact (hB t).2
  simp_rw [scatteringReducedPrimitive, scatteringReducedSolution, ← tsum_mul_left]
  refine intervalIntegral_tsum_of_uniform_bound hr
    (fun n ↦ intervalIntegrable_bounded_mul hq hNorm (continuous_scatteringReducedTerm hq hNorm n))
    (((Real.summable_pow_div_factorial (C * r ^ 2)).mul_left r).mul_left C) ?_
  intro n t ht
  rw [norm_mul]
  exact mul_le_mul (hNorm t) (norm_scatteringReducedTerm_le_uniform hq hB n ht) (norm_nonneg _) hC

/-- The regular reduced radial wave solves the Volterra integral equation. -/
theorem scatteringReducedSolution_eq_integral {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    scatteringReducedSolution q r = r + ∫ s in 0..r, scatteringReducedPrimitive q s := by
  let A (n : ℕ) := r * ((C * r ^ 2) ^ n / (n.factorial : ℝ))
  let F (n : ℕ) (s : ℝ) := ∫ t in 0..s, q t * scatteringReducedTerm q n t
  have hC := (hB 0).1.trans (hB 0).2
  have hNorm (t : ℝ) : ‖q t‖ ≤ C := by
    rw [Real.norm_of_nonneg (hB t).1]
    exact (hB t).2
  have hInt (n : ℕ) : Continuous (F n) := intervalIntegral.continuous_primitive
    (fun a b ↦ intervalIntegrable_bounded_mul (a := a) (b := b) hq hNorm
      (continuous_scatteringReducedTerm hq hNorm n)) 0
  have hBound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 r) : ‖F n s‖ ≤ (C * A n) * r := by
    have hP : ‖F n s‖ ≤ (C * A n) * |s - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' : t ∈ Icc 0 r := by
        rw [uIoc_of_le hs.1] at ht
        exact ⟨ht.1.le, ht.2.trans hs.2⟩
      rw [norm_mul]
      exact mul_le_mul (hNorm t) (norm_scatteringReducedTerm_le_uniform hq hB n ht') (norm_nonneg _) hC
    rw [sub_zero, abs_of_nonneg hs.1] at hP
    exact hP.trans (mul_le_mul_of_nonneg_left hs.2 (by dsimp only [A]; positivity))
  have hOuter := intervalIntegral_tsum_of_uniform_bound hr (fun n ↦ (hInt n).intervalIntegrable 0 r)
    ((((Real.summable_pow_div_factorial (C * r ^ 2)).mul_left r).mul_left C).mul_right r) hBound
  have hEq : (∫ s in 0..r, scatteringReducedPrimitive q s) = ∫ s in 0..r, ∑' n, F n s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    exact scatteringReducedPrimitive_eq_tsum hq hB hs.1
  rw [scatteringReducedSolution, (summable_scatteringReducedTerm hq hB hr).tsum_eq_zero_add, hEq, hOuter]
  rfl

theorem integrableOn_scatteringReducedPotential {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) :
    IntegrableOn (fun t ↦ q t * scatteringReducedSolution q t) (Icc 0 R) volume := by
  have hC := continuousOn_scatteringReducedSolution hq hB R
  have hg := hC.integrableOn_compact (μ := volume) isCompact_Icc
  have hBound := (continuousOn_const.mul hC.norm).integrableOn_compact (μ := volume) isCompact_Icc
    (f := fun t ↦ C * ‖scatteringReducedSolution q t‖)
  refine hBound.mono' (hq.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hB t).1]
  exact mul_le_mul_of_nonneg_right (hB t).2 (norm_nonneg _)

theorem continuousOn_scatteringReducedPrimitive {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) :
    ContinuousOn (scatteringReducedPrimitive q) (Icc 0 R) := by
  rw [← uIcc_of_le hR]
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le hR]
  exact integrableOn_scatteringReducedPotential hq hB

theorem absolutelyContinuous_scatteringReducedPrimitive {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (scatteringReducedPrimitive q) 0 R := by
  refine IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral ?_ left_mem_uIcc
  apply intervalIntegrable_iff.2
  rw [uIoc_of_le hR]
  exact (integrableOn_scatteringReducedPotential hq hB).mono_set Ioc_subset_Icc_self

/-- The regular reduced wave has the expected first derivative at every
strictly positive radius. -/
theorem hasDerivAt_scatteringReducedSolution {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 < r) :
    HasDerivAt (scatteringReducedSolution q) (1 + scatteringReducedPrimitive q r) r := by
  have hR : 0 ≤ r + 1 := by linarith
  have hCont := continuousOn_scatteringReducedPrimitive hq hB hR
  have hAt := hCont.continuousAt (Icc_mem_nhds hr (lt_add_one r))
  have hMeas : StronglyMeasurableAtFilter (scatteringReducedPrimitive q) (𝓝 r) volume :=
    ⟨Icc 0 (r + 1), Icc_mem_nhds hr (lt_add_one r), hCont.aestronglyMeasurable measurableSet_Icc⟩
  have hI : IntervalIntegrable (scatteringReducedPrimitive q) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact hCont.mono (Icc_subset_Icc_right (lt_add_one r).le)
  refine ((hasDerivAt_id r).add
    (intervalIntegral.integral_hasDerivAt_right hI hMeas hAt)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with t ht
  exact scatteringReducedSolution_eq_integral hq hB ht.le

end
end BoseEinstein

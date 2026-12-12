import BoseEinstein.SoftPathSplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Exponential integration over the future of a bounded measurable path action. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere.Wiener
open private integral_time_eq_intervalIntegral smul_integral_time_affine from BoseEinstein.SoftPathSplit

noncomputable section

/-- Differentiate the exponential of the remaining action and integrate
over the location of the first factor. The integrand may be discontinuous. -/
theorem exp_integral_time_sub_one_eq_integral_suffix (f : Time → ℝ) (hf : Measurable f)
    {C : ℝ} (hNonneg : ∀ u, 0 ≤ f u) (hBound : ∀ u, f u ≤ C) :
    Real.exp (∫ u : Time, f u) - 1 =
      ∫ u : Time, f u * Real.exp ((1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v)) := by
  let F (x : ℝ) := f (projIcc 0 1 zero_le_one x)
  have hF : Measurable F := hf.comp continuous_projIcc.measurable
  have hInt {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable F volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    have hConst : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    exact hConst.mono' hF.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hNonneg _)]
      exact hBound _)
  let P (x : ℝ) := ∫ s in 0..x, F s
  let G (x : ℝ) := P 1 - P x
  let g (x : ℝ) := Real.exp (G x)
  have hRange (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : G x ∈ Iic C := by
    rw [uIcc_of_le zero_le_one] at hx
    have hSum := intervalIntegral.integral_add_adjacent_intervals (hInt hx.1) (hInt hx.2)
    have hTail : (∫ u in x..1, F u) ≤ (1 - x) * C := by
      calc
        _ ≤ ∫ _u in x..1, C := intervalIntegral.integral_mono_on hx.2 (hInt hx.2)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C) volume x 1) (fun u _ ↦ hBound _)
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hC : 0 ≤ C := (hNonneg 0).trans (hBound 0)
    have hMul : (1 - x) * C ≤ C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith [hx.1] : 1 - x ≤ 1) hC
    change P 1 - P x ≤ C
    linarith [hTail.trans hMul]
  have hLip : LipschitzOnWith (Real.exp C).toNNReal Real.exp (Iic C) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp) _ (convex_Iic C)
    intro x hx
    rw [Real.deriv_exp]
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.norm_of_nonneg (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr hx
  have hConst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ P 1) 0 1 :=
    (LipschitzWith.const (α := ℝ) (P 1)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hAC : AbsolutelyContinuousOnInterval g 0 1 :=
    hLip.comp_absolutelyContinuousOnInterval hRange (hConst.sub
      ((hInt zero_le_one).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)))
  have hDiff : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), deriv g x = -(F x * g x) := by
    have hd := (hInt zero_le_one).ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hd] with x hx hx₀
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Ioc_subset_Icc_self hx₀
    have hDx : HasDerivAt P (F x) x := hx hx' 0 (by simp)
    have hg := ((hasDerivAt_const x (P 1)).sub hDx).exp
    change HasDerivAt g (g x * (0 - F x)) x at hg
    rw [hg.deriv]
    ring
  have hFTC := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  rw [integral_congr_ae hDiff, integral_neg] at hFTC
  have h₀ : g 0 = Real.exp (∫ u : Time, f u) := by
    simp only [g, G, P, intervalIntegral.integral_same, sub_zero, integral_time_eq_intervalIntegral, F]
  have h₁ : g 1 = 1 := by simp [g, G]
  rw [h₀, h₁] at hFTC
  have hTime : (∫ u : Time, f u * Real.exp ((1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v))) =
      ∫ x in Ioc (0 : ℝ) 1, F x * g x := by
    rw [integral_time_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    let u : Time := projIcc 0 1 zero_le_one x
    have hu : (u : ℝ) = x := by rw [show u = projIcc 0 1 zero_le_one x from rfl, projIcc_of_mem _ (Ioc_subset_Icc_self hx)]
    have hAff := smul_integral_time_affine f (suffixTime u) (1 - (u : ℝ)) (u : ℝ) (fun _ ↦ rfl)
    rw [hu, show x + (1 - x) = 1 by ring] at hAff
    have hTail : (∫ s in x..1, F s) = G x := by
      have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt hx.1.le) (hInt hx.2)
      change P x + _ = P 1 at hAdd
      dsimp only [G]
      linarith
    change f u * Real.exp ((1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v)) = F x * g x
    rw [hu, hAff.trans hTail]
  rw [hTime]
  linarith

end
end BoseEinstein

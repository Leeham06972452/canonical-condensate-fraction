import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A lower-tail bound from independent second moments

This is the Chernoff estimate for the reference occupation count on the
momentum annulus. The bound needs only nonnegativity, independence and
finite second moments, as supplied there by the geometric occupations.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f (y : ℝ) := 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hd (y : ℝ) : HasDerivAt f (y - 1 + Real.exp (-y)) y := by
    convert (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 2).div_const 2)).sub ((hasDerivAt_id' y).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun y ↦ (hd y).differentiableAt) (fun y ↦ by
    rw [(hd y).deriv]
    linarith [Real.add_one_le_exp (-y)])
  have h := hm hx
  dsimp only [f] at h
  norm_num at h
  linarith

private theorem mgf_nonpos_le_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf X μ (-t) ≤ Real.exp (-t * (∫ ω, X ω ∂μ) + (t ^ 2 / 2) * (∫ ω, X ω ^ 2 ∂μ)) := by
  let c := t ^ 2 / 2
  have hExp : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ :=
    (integrable_const (1 : ℝ)).mono' ((hX.aemeasurable.const_mul (-t)).exp.aestronglyMeasurable) (hX₀.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hω))
  have hlin : Integrable (fun ω ↦ 1 - t * X ω) μ := (integrable_const (1 : ℝ)).sub (hX.const_mul t)
  have hpoly : Integrable (fun ω ↦ 1 - t * X ω + c * X ω ^ 2) μ := hlin.add (hX2.const_mul c)
  calc
    _ ≤ ∫ ω, 1 - t * X ω + c * X ω ^ 2 ∂μ := integral_mono_ae hExp hpoly
      (hX₀.mono fun ω hω ↦ by
        have h := exp_neg_le_quadratic (mul_nonneg ht hω)
        rw [← neg_mul] at h
        convert h using 1
        dsimp only [c]
        ring)
    _ = 1 + (-t * (∫ ω, X ω ∂μ) + c * (∫ ω, X ω ^ 2 ∂μ)) := by
      rw [integral_add hlin (hX2.const_mul c),
        integral_sub (integrable_const (1 : ℝ)) (hX.const_mul t), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      ring
    _ ≤ _ := by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp _

theorem independent_lower_tail_of_secondMoments {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ)
    (hX : ∀ i, Integrable (X i) μ) (hX2 : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (hX₀ : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    {t : ℝ} (ht : 0 ≤ t) (deficit : ℝ) :
    μ.real {ω | (∑ i ∈ S, X i ω) ≤ (∑ i ∈ S, ∫ ω, X i ω ∂μ) - deficit} ≤
      Real.exp (-t * deficit + (t ^ 2 / 2) * (∑ i ∈ S, ∫ ω, X i ω ^ 2 ∂μ)) := by
  classical
  let _ := hInd.isProbabilityMeasure
  let Y := ∑ i ∈ S, X i
  let m := ∑ i ∈ S, ∫ ω, X i ω ∂μ
  let q := ∑ i ∈ S, ∫ ω, X i ω ^ 2 ∂μ
  let c := t ^ 2 / 2
  have hY : Integrable Y μ := integrable_finsetSum' _ (fun i _ ↦ hX i)
  have hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
    filter_upwards [eventually_all_finset S |>.2 (fun i _ ↦ hX₀ i)] with ω h
    simp only [Y, Finset.sum_apply]
    exact Finset.sum_nonneg h
  have hExp : Integrable (fun ω ↦ Real.exp (-t * Y ω)) μ :=
    (integrable_const (1 : ℝ)).mono' ((hY.aemeasurable.const_mul (-t)).exp.aestronglyMeasurable) (hY₀.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hω))
  have hm : mgf Y μ (-t) ≤ Real.exp (-t * m + c * q) := by
    rw [show mgf Y μ (-t) = ∏ i ∈ S, mgf (X i) μ (-t) from
      hInd.mgf_sum₀ (fun i ↦ (hX i).aemeasurable) S]
    calc
      _ ≤ ∏ i ∈ S, Real.exp (-t * (∫ ω, X i ω ∂μ) + c * (∫ ω, X i ω ^ 2 ∂μ)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) (fun i _ ↦
          mgf_nonpos_le_secondMoment μ (hX i) (hX2 i) (hX₀ i) ht)
      _ = _ := by rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change μ.real {ω | (∑ i ∈ S, X i ω) ≤ m - deficit} ≤ Real.exp (-t * deficit + c * q)
  simp_rw [← Finset.sum_apply]
  calc
    _ ≤ Real.exp (-(-t) * (m - deficit)) * mgf Y μ (-t) :=
      measure_le_le_exp_mul_mgf (m - deficit) (neg_nonpos.mpr ht) hExp
    _ ≤ Real.exp (-(-t) * (m - deficit)) * Real.exp (-t * m + c * q) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end BoseEinstein

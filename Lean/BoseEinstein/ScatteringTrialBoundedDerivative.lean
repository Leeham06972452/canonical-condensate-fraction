import BoseEinstein.ScatteringTrialCutoffProfiles

/-!
# Continuous radial derivative for a bounded repulsion

The boundary profile of a bounded repulsion is differentiable at every
positive radius up to the cutoff. Its derivative is nonnegative and
vanishes at the origin at least linearly.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The regular radial derivative with its continuous value at the origin. -/
def boundedScatteringRadialDerivative (V : ℝ → ℝ) (R r : ℝ) : ℝ :=
  if 0 < r then deriv (boundedScatteringRadialInterior V R) r else 0

private theorem scatteringReducedCoefficient_bounded_data {V : ℝ → ℝ} {C : ℝ}
    (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (r : ℝ) :
    scatteringReducedCoefficient V r ∈ Icc (0 : ℝ) (C / (2 * rescaledKineticCoefficient)) :=
  ⟨div_nonneg (hV r).1 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le),
    div_le_div_of_nonneg_right (hV r).2 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)⟩

theorem boundedScatteringRadialInterior_origin_pos {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (hR : 0 < R) :
    0 < boundedScatteringRadialInterior V R 0 := by
  have hq : Measurable (scatteringReducedCoefficient V) := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hR' := hR.trans_le (scatteringReducedSolution_bounds hq (scatteringReducedCoefficient_bounded_data hV) hR.le).1
  simp only [boundedScatteringRadialInterior, scatteringRadialRatio, lt_irrefl, ite_false, mul_one]
  exact div_pos hR hR'

private theorem boundedScatteringRadialDerivative_formula {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hr : 0 < r) :
    let q := scatteringReducedCoefficient V
    boundedScatteringRadialDerivative V R r = (R / scatteringReducedSolution q R) *
      ((r * (1 + scatteringReducedPrimitive q r) - scatteringReducedSolution q r) / r ^ 2) := by
  let q := scatteringReducedCoefficient V
  have hq : Measurable q := hMeas.div_const (2 * rescaledKineticCoefficient)
  rw [boundedScatteringRadialDerivative, ite_eq_left hr]
  exact ((hasDerivAt_scatteringRadialRatio hq (scatteringReducedCoefficient_bounded_data hV) hr).const_mul _).deriv

private theorem boundedScatteringRadialDerivative_nonneg_le_linear {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (hr : r ∈ Icc (0 : ℝ) R) :
    let Q := C / (2 * rescaledKineticCoefficient)
    0 ≤ boundedScatteringRadialDerivative V R r ∧
      boundedScatteringRadialDerivative V R r ≤ (Q * Real.exp (Q * R ^ 2)) * (r / 2) := by
  let q := scatteringReducedCoefficient V
  let Q := C / (2 * rescaledKineticCoefficient)
  have hq : Measurable q := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hB := scatteringReducedCoefficient_bounded_data hV
  have hQ : 0 ≤ Q := (hB 0).1.trans (hB 0).2
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp [boundedScatteringRadialDerivative]
  · have hSol := (scatteringReducedSolution_bounds hq hB hR.le).1
    have hSolPos := hR.trans_le hSol
    have hMul₀ : 0 ≤ R / scatteringReducedSolution q R := div_nonneg hR.le hSolPos.le
    have hMul₁ : R / scatteringReducedSolution q R ≤ 1 := (div_le_one hSolPos).2 hSol
    have hSlope : 0 ≤ (r * (1 + scatteringReducedPrimitive q r) - scatteringReducedSolution q r) / r ^ 2 :=
      div_nonneg (sub_nonneg.2 (scatteringReducedSolution_le_mul_slope hq hB h.le)) (sq_nonneg _)
    rw [boundedScatteringRadialDerivative_formula hMeas hV h]
    refine ⟨mul_nonneg hMul₀ hSlope, (mul_le_of_le_one_left hSlope hMul₁).trans ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos h)).2
    have hSolR := (scatteringReducedSolution_bounds hq hB h.le).1
    have hPrim := mul_le_mul_of_nonneg_left (scatteringReducedPrimitive_le hq hB h.le hr.2) h.le
    change r * scatteringReducedPrimitive q r ≤ r * ((Q * Real.exp (Q * R ^ 2)) * (r ^ 2 / 2)) at hPrim
    nlinarith only [hSolR, hPrim]

theorem continuousOn_boundedScatteringRadialDerivative {V : ℝ → ℝ} {C R : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) :
    ContinuousOn (boundedScatteringRadialDerivative V R) (Icc 0 R) := by
  let q := scatteringReducedCoefficient V
  let Q := C / (2 * rescaledKineticCoefficient)
  have hq : Measurable q := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hB := scatteringReducedCoefficient_bounded_data hV
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    change Tendsto (boundedScatteringRadialDerivative V R) (𝓝[Icc 0 R] 0) (𝓝 (boundedScatteringRadialDerivative V R 0))
    rw [boundedScatteringRadialDerivative, ite_eq_right (lt_irrefl _)]
    have hC : Continuous (fun t : ℝ ↦ (Q * Real.exp (Q * R ^ 2)) * (t / 2)) := by fun_prop
    have h' : Tendsto (fun t : ℝ ↦ (Q * Real.exp (Q * R ^ 2)) * (t / 2)) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, zero_div, mul_zero] using
        hC.continuousAt.continuousWithinAt (s := Icc 0 R) (x := 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (boundedScatteringRadialDerivative_nonneg_le_linear hMeas hV hR ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (boundedScatteringRadialDerivative_nonneg_le_linear hMeas hV hR ht).2
  · let F (t : ℝ) := (R / scatteringReducedSolution q R) *
        ((t * (1 + scatteringReducedPrimitive q t) - scatteringReducedSolution q t) / t ^ 2)
    have hNum : ContinuousOn (fun t : ℝ ↦ t * (1 + scatteringReducedPrimitive q t) - scatteringReducedSolution q t)
        (Icc 0 R) := (continuousOn_id.mul (continuousOn_const.add
      (continuousOn_scatteringReducedPrimitive hq hB hR.le))).sub (continuousOn_scatteringReducedSolution hq hB R)
    have hCF : ContinuousWithinAt F (Icc 0 R) r :=
      (((hNum r hr).div ((continuous_id.pow 2).continuousWithinAt) (pow_ne_zero _ hp.ne')).const_mul _)
    have hEq : boundedScatteringRadialDerivative V R =ᶠ[𝓝[Icc 0 R] r] F := by
      filter_upwards [(eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds] with t ht
      exact boundedScatteringRadialDerivative_formula hMeas hV ht
    exact hCF.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin hr)

theorem boundedScatteringRadialDerivative_nonneg {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hR : 0 < R) (hr : r ∈ Icc (0 : ℝ) R) :
    0 ≤ boundedScatteringRadialDerivative V R r :=
  (boundedScatteringRadialDerivative_nonneg_le_linear hMeas hV hR hr).1

theorem boundedScatteringRadialDerivative_primitive {V : ℝ → ℝ} {C R r : ℝ}
    (hMeas : Measurable V) (hV : ∀ t, V t ∈ Icc (0 : ℝ) C) (hr : r ∈ Icc (0 : ℝ) R) :
    (∫ t in 0..r, boundedScatteringRadialDerivative V R t) =
      boundedScatteringRadialInterior V R r - boundedScatteringRadialInterior V R 0 := by
  let q := scatteringReducedCoefficient V
  have hq : Measurable q := hMeas.div_const (2 * rescaledKineticCoefficient)
  have hB := scatteringReducedCoefficient_bounded_data hV
  have hAC : AbsolutelyContinuousOnInterval (boundedScatteringRadialInterior V R) 0 r :=
    (absolutelyContinuous_scatteringRadialRatio hq hB hr.1).const_mul (R / scatteringReducedSolution q R)
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  apply Eventually.of_forall
  intro t ht
  rw [uIoc_of_le hr.1] at ht
  exact ite_eq_left ht.1

end
end BoseEinstein

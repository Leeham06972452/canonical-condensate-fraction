import BoseEinstein.ScatteringReducedExterior
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regularity of the radial wave at the origin

Dividing the reduced wave by the radius gives a finite limit at the
origin. Bounds on its derivative and the mean value theorem give
absolute continuity up to that endpoint.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

/-- The regular radial wave before normalizing its exterior value. -/
def scatteringRadialRatio (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then scatteringReducedSolution q r / r else 1

theorem scatteringRadialRatio_bounds {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    1 ≤ scatteringRadialRatio q r ∧ scatteringRadialRatio q r ≤ Real.exp (C * r ^ 2) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [scatteringRadialRatio]
  · have hG := scatteringReducedSolution_bounds hq hB h.le
    rw [scatteringRadialRatio, ite_eq_left h]
    refine ⟨(le_div_iff₀ h).2 ?_, (div_le_iff₀ h).2 ?_⟩
    · simpa only [one_mul] using hG.1
    · exact hG.2.trans_eq (mul_comm _ _)

theorem hasDerivAt_scatteringRadialRatio {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 < r) :
    HasDerivAt (scatteringRadialRatio q)
      ((r * (1 + scatteringReducedPrimitive q r) - scatteringReducedSolution q r) / r ^ 2) r := by
  have h := ((hasDerivAt_scatteringReducedSolution hq hB hr).div (hasDerivAt_id r) hr.ne')
  have h' : HasDerivAt (fun t : ℝ ↦ scatteringReducedSolution q t / t)
      ((r * (1 + scatteringReducedPrimitive q r) - scatteringReducedSolution q r) / r ^ 2) r :=
    h.congr_deriv (by simp only [id_eq, mul_one]; ring)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with t ht
  simp only [scatteringRadialRatio, ite_eq_left ht]

theorem continuousOn_scatteringRadialRatio {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) :
    ContinuousOn (scatteringRadialRatio q) (Icc 0 R) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    change Tendsto (scatteringRadialRatio q) (𝓝[Icc 0 R] 0) (𝓝 (scatteringRadialRatio q 0))
    rw [scatteringRadialRatio, ite_eq_right (lt_irrefl _)]
    have hc : Continuous (fun x : ℝ ↦ Real.exp (C * x ^ 2)) := by fun_prop
    have h := (hc.continuousAt (x := 0)).continuousWithinAt (s := Icc 0 R)
    have h' : Tendsto (fun x : ℝ ↦ Real.exp (C * x ^ 2)) (𝓝[Icc 0 R] 0) (𝓝 1) := by
      simpa only [ContinuousWithinAt, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (scatteringRadialRatio_bounds hq hB hx.1).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (scatteringRadialRatio_bounds hq hB hx.1).2
  · exact (hasDerivAt_scatteringRadialRatio hq hB hp).continuousAt.continuousWithinAt

private theorem abs_deriv_scatteringRadialRatio_le {q : ℝ → ℝ} {C R r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 < r) (hR : r ≤ R) :
    |deriv (scatteringRadialRatio q) r| ≤ (C * Real.exp (C * R ^ 2)) * R := by
  let A := C * Real.exp (C * R ^ 2)
  have hA : 0 ≤ A := mul_nonneg ((hB 0).1.trans (hB 0).2) (Real.exp_pos _).le
  have hG := scatteringReducedSolution_bounds hq hB hr.le
  rw [(hasDerivAt_scatteringRadialRatio hq hB hr).deriv,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 (scatteringReducedSolution_le_mul_slope hq hB hr.le))
      (sq_nonneg r))]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  calc
    _ ≤ r * scatteringReducedPrimitive q r := by linarith only [hG.1]
    _ ≤ r * (A * (r ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (scatteringReducedPrimitive_le hq hB hr.le hR) hr.le
    _ = (A * r ^ 2) * (r / 2) := by ring
    _ ≤ (A * r ^ 2) * R := mul_le_mul_of_nonneg_left (by linarith only [hR, hr]) (by positivity)
    _ = _ := by dsimp only [A]; ring

theorem absolutelyContinuous_scatteringRadialRatio {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (scatteringRadialRatio q) 0 R := by
  let F := scatteringRadialRatio q
  let K := (C * Real.exp (C * R ^ 2)) * R
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg ((hB 0).1.trans (hB 0).2) (Real.exp_pos _).le) hR
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K.toNNReal)
  rw [uIcc_of_le hR, lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hK]
  have hL (x y : ℝ) (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hxy : x < y) :
      dist (F x) (F y) ≤ K * dist x y := by
    have hC := (continuousOn_scatteringRadialRatio hq hB (R := R)).mono (Icc_subset_Icc hx.1 hy.2)
    obtain ⟨z, hz, hp⟩ := exists_deriv_eq_slope F hxy hC
      (fun t ht ↦ (hasDerivAt_scatteringRadialRatio hq hB (hx.1.trans_lt ht.1)).differentiableAt.differentiableWithinAt)
    have hEq := (eq_div_iff (sub_pos.2 hxy).ne').1 hp
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (F x) (F y), abs_sub_comm x y,
      ← hEq, abs_mul, abs_of_nonneg (sub_nonneg.2 hxy.le)]
    exact mul_le_mul_of_nonneg_right (abs_deriv_scatteringRadialRatio_le hq hB (hx.1.trans_lt hz.1)
      (hz.2.le.trans hy.2)) (sub_nonneg.2 hxy.le)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | he | hyx
  · exact hL x y hx hy hxy
  · subst y
    simp only [dist_self, mul_zero, le_refl]
  · rw [dist_comm (F x), dist_comm x]
    exact hL y x hy hx hyx

end
end BoseEinstein

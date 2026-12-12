import BoseEinstein.StaticProbeHardSphereDerivative
import BoseEinstein.SparseFieldTimeCut

/-! The short-time probe perturbation on fixed Wiener samples. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical
open private abs_repulsiveExpSlope_le from BoseEinstein.StaticProbeHardSphereDerivative
open private exp_neg_remainder_le from BoseEinstein.SoftPathControl

noncomputable section

private theorem continuous_sampledTrajectory_time (b : Box) (p : WienerSample b) :
    Continuous (fun t ↦ sampledTrajectory b t p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold Function.uncurry
  change Continuous (fun q : ℝ × Time ↦
    fun i j ↦ p.2 i j + ((Real.sqrt (2 * q.1) * p.1 (i,j) q.2 : ℝ) : AddCircle b.side.val))
  fun_prop

private theorem eventually_sampledTrajectory_staysAllowed (b : Box) (a : {a : ℝ // 0 < a})
    {p : WienerSample b} (hp : p.2 ∈ allowed b.particles b.side a.val) :
    ∀ᶠ t in 𝓝[>] 0, sampledTrajectory b t p ∈ staysAllowed b.particles b.side a.val := by
  have h0 : sampledTrajectory b 0 p ∈ staysAllowed b.particles b.side a.val := by
    intro X hX
    obtain ⟨u, rfl⟩ := hX
    change samplePosition b 0 u p ∈ _
    rwa [samplePosition_zero_time]
  exact (continuous_sampledTrajectory_time b p).continuousAt.continuousWithinAt
    ((staysAllowed_open b.particles b.side a.val).mem_nhds h0)

private theorem tendsto_sampledStaticFieldOccupation (b : Box) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (p : WienerSample b)
    (hCont : ∀ i, ContinuousAt w (p.2 i)) :
    Tendsto (fun t ↦ staticFieldHalfOccupation b w (sampledTrajectory b t p)) (𝓝[>] 0)
      (𝓝 (cutFieldSum b w p.2)) := by
  let G (t : ℝ) (u : Time) := ∑ i : Fin b.particles, w (samplePosition b t u p i)
  have hG (t : ℝ) : Measurable (G t) := Finset.measurable_fun_sum _ (fun i _ ↦
    hw.comp (((continuous_apply i).comp (sampledTrajectory b t p).continuous).measurable))
  have hTime (u : Time) : Tendsto (fun t ↦ G t u) (𝓝[>] 0) (𝓝 (G 0 u)) := by
    apply tendsto_finsetSum
    intro i _
    let X := fun t ↦ samplePosition b t u p i
    have hX : Continuous X := (continuous_apply i).comp
      ((continuous_eval_const u).comp (continuous_sampledTrajectory_time b p))
    have hX0 : X 0 = p.2 i := congrFun (samplePosition_zero_time b u p) i
    have hAt := hX.continuousAt (x := (0 : ℝ))
    change Tendsto X (𝓝 0) (𝓝 (X 0)) at hAt
    rw [hX0] at hAt
    have h := (hCont i).tendsto.comp (hAt.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa only [Function.comp_def, X, samplePosition_zero_time] using h
  have hBound {t : ℝ} (u : Time) : ‖G t u‖ ≤ b.particles * C := by
    calc
      _ ≤ ∑ i : Fin b.particles, ‖w (samplePosition b t u p i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum (fun i _ ↦ hwC (samplePosition b t u p i))
      _ = _ := by simp
  have hLim := tendsto_integral_filter_of_dominated_convergence (f := G 0) (F := G)
    (μ := (volume : Measure Time)) (l := 𝓝[>] 0) (fun _ ↦ (b.particles : ℝ) * C)
    (Eventually.of_forall (fun t ↦ (hG t).aestronglyMeasurable))
    (Eventually.of_forall (fun _ ↦ Eventually.of_forall hBound)) (integrable_const _)
    (Eventually.of_forall hTime)
  have h0 : (∫ u, G 0 u) = cutFieldSum b w p.2 := by
    simp only [G, samplePosition_zero_time, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, cutFieldSum]
  rwa [h0] at hLim

/-- The real multiplying coefficient in the difference of the field-weighted
and unperturbed killed transition operators, divided by elapsed time. -/
def sampledStaticProbeSlope (b : Box) (a : {a : ℝ // 0 < a}) (w : Torus b.side → ℝ)
    (t : ℝ) (p : WienerSample b) : ℝ :=
  (staysAllowed b.particles b.side a.val).indicator (fun ω ↦
    (Real.exp (-t * staticFieldHalfOccupation b w ω) - 1) / t) (sampledTrajectory b t p)

theorem measurable_sampledStaticProbeSlope (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (t : ℝ) : Measurable (sampledStaticProbeSlope b a w t) := by
  have h := (((measurable_staticFieldHalfOccupation b hw).const_mul (-t)).exp.sub_const 1).div_const t
  exact (h.indicator (staysAllowed_open b.particles b.side a.val).measurableSet).comp
    (sampledTrajectory_preserving b t).measurable

theorem abs_sampledStaticProbeSlope_le (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C)
    (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) (p : WienerSample b) :
    |sampledStaticProbeSlope b a w t p| ≤ b.particles * C := by
  unfold sampledStaticProbeSlope
  by_cases hp : sampledTrajectory b t p ∈ staysAllowed b.particles b.side a.val
  · rw [Set.indicator_of_mem hp]
    have hA : 0 ≤ staticFieldHalfOccupation b w (sampledTrajectory b t p) :=
      integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
    exact (abs_repulsiveExpSlope_le hA ht).trans (by
      simpa only [Real.norm_of_nonneg hA] using norm_staticFieldHalfOccupation_le b hwC (sampledTrajectory b t p))
  · rw [Set.indicator_of_notMem hp, abs_zero]
    positivity

theorem tendsto_sampledStaticProbeSlope_of_allowed_of_continuousAt (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {p : WienerSample b}
    (hp : p.2 ∈ allowed b.particles b.side a.val) (hCont : ∀ i, ContinuousAt w (p.2 i)) :
    Tendsto (fun t ↦ sampledStaticProbeSlope b a w t p) (𝓝[>] 0) (𝓝 (-cutFieldSum b w p.2)) := by
  let A (t : ℝ) := staticFieldHalfOccupation b w (sampledTrajectory b t p)
  let M := (b.particles : ℝ) * C
  have hA (t : ℝ) : 0 ≤ A t := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
  have hB (t : ℝ) : A t ≤ M := by
    have h : ‖A t‖ ≤ M := norm_staticFieldHalfOccupation_le b hwC (sampledTrajectory b t p)
    simpa only [Real.norm_of_nonneg (hA t)] using h
  have hR : Tendsto (fun t : ℝ ↦ (Real.exp (-t * A t) - 1) / t + A t) (𝓝[>] 0) (𝓝 0) := by
    have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(Real.exp (-t * A t) - 1) / t + A t‖ ≤ t * M ^ 2 := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      change 0 < t at ht
      have hEq : (Real.exp (-t * A t) - 1) / t + A t =
          (Real.exp (-(t * A t)) - 1 + t * A t) / t := by field_simp
      rw [hEq, Real.norm_of_nonneg (div_nonneg (by linarith [Real.add_one_le_exp (-(t * A t))]) ht.le)]
      apply (div_le_iff₀ ht).2
      calc
        _ ≤ (t * A t) ^ 2 := exp_neg_remainder_le (mul_nonneg ht.le (hA t))
        _ ≤ (t * M) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.le (hA t))
          (mul_le_mul_of_nonneg_left (hB t) ht.le) _
        _ = t * M ^ 2 * t := by ring
    have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hDom (by simpa only [zero_mul] using hId.mul_const (M ^ 2))
  have hMean := tendsto_sampledStaticFieldOccupation b hw hwC p hCont
  have h := hR.sub hMean
  simp only [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_sampledTrajectory_staysAllowed b a hp] with t ht
  change (Real.exp (-t * A t) - 1) / t + A t - A t = sampledStaticProbeSlope b a w t p
  rw [add_sub_cancel_right, sampledStaticProbeSlope, Set.indicator_of_mem ht]

theorem tendsto_sampledStaticProbeSlope_of_allowed (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {p : WienerSample b}
    (hp : p.2 ∈ allowed b.particles b.side a.val) :
    Tendsto (fun t ↦ sampledStaticProbeSlope b a w t p) (𝓝[>] 0) (𝓝 (-cutFieldSum b w p.2)) :=
  tendsto_sampledStaticProbeSlope_of_allowed_of_continuousAt b a hw.measurable hw₀ hwC hp (fun _ ↦ hw.continuousAt)

end
end BoseEinstein

import BoseEinstein.InteractionEnergy
import BoseEinstein.TorusWindings
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integral of a periodized bounded repulsion

Unfolding torus volume gives a bound by the Euclidean integral,
independent of the box size.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem BoundedRepulsion.integrable_value (w : BoundedRepulsion) :
    Integrable w.value := by
  obtain ⟨C, hC⟩ := w.bounded
  let S := Metric.closedBall (0 : Position) w.range
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS' : (volume : Measure Position) S < ∞ := (isCompact_closedBall _ _).measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Position).restrict S) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  have hI : Integrable w.value ((volume : Measure Position).restrict S) := by
    apply (integrable_const C).mono' w.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (w.nonnegative x)]
      exact hC x)
  have heq : S.indicator w.value = w.value := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      symm
      apply w.zero_outside
      simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  rw [← heq, integrable_indicator_iff hS]
  exact hI

/-- The integrated Euclidean repulsion, which is finite for the allowed potentials. -/
def BoundedRepulsion.integralValue (w : BoundedRepulsion) : ℝ :=
  ∫ x : Position, w.value x

theorem BoundedRepulsion.integralValue_nonneg (w : BoundedRepulsion) :
    0 ≤ w.integralValue :=
  integral_nonneg w.nonnegative

theorem BoundedRepulsion.lintegral_periodize_le (w : BoundedRepulsion) (L : SideLength) :
    (∫⁻ x : Torus L, ENNReal.ofReal (w.periodize L x)) ≤ ENNReal.ofReal w.integralValue := by
  let F (z : Fin 3 → ℝ) := ENNReal.ofReal (w.value (WithLp.toLp 2 z))
  let G (n : Mode) (x : Torus L) :=
    F (fun j ↦ liftedCoordinate L (x j) + (n j : ℝ) * L.val)
  have hF : Measurable F :=
    (w.measurable.comp (WithLp.measurable_toLp 2 (Fin 3 → ℝ))).ennreal_ofReal
  have hG (n : Mode) : Measurable (G n) :=
    hF.comp (measurable_pi_iff.mpr (fun j ↦
      ((measurable_liftedCoordinate L).comp (measurable_pi_apply j)).add_const _))
  have hJ : (∫⁻ z, F z) = ENNReal.ofReal w.integralValue := by
    calc
      _ = ∫⁻ x : Position, ENNReal.ofReal (w.value x) :=
        (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp w.measurable.ennreal_ofReal
      _ = _ := (ofReal_integral_eq_lintegral_ofReal w.integrable_value
        (Filter.Eventually.of_forall w.nonnegative)).symm
  rw [← hJ, lintegral_eq_tsum_winding_pi L hF, ← lintegral_tsum (fun n ↦ (hG n).aemeasurable)]
  apply lintegral_mono
  intro x
  let f (n : Mode) := w.value (WithLp.toLp 2 (fun j ↦ liftedCoordinate L (x j) + (n j : ℝ) * L.val))
  have h₀ (n : Mode) : 0 ≤ f n := w.nonnegative _
  have heq : w.periodize L x = ∑' n, f n := by
    unfold BoundedRepulsion.periodize f
    simp only [mul_comm L.val]
  change ENNReal.ofReal (w.periodize L x) ≤ ∑' n, ENNReal.ofReal (f n)
  rw [heq]
  by_cases hf : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg h₀ hf).le
  · simp [tsum_eq_zero_of_not_summable hf]

end
end BoseEinstein

import OAI.Analysis.HardSphere.Geometry.KilledObservable
import BoseEinstein.Model

/-!
# Weighted Brownian path averages

A bounded path weight gives a bounded expectation of an endpoint
observable. Products of weights on the prefix and suffix compose the
corresponding expectations by independent Brownian increments.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
noncomputable section

/-- A weighted endpoint expectation for Brownian paths with a fixed start. -/
def weightedFreePathAverage (b : Box) (t : ℝ) (w : ConfigurationPath b.particles b.side → ℝ)
    (g : Configuration b → ℂ) (X : Configuration b) : ℂ :=
  ∫ u, (w (freeTrajectory b.particles b.side t u X) : ℂ) * g (freeTrajectory b.particles b.side t u X 1)
    ∂coordinateWiener b.particles

theorem measurable_weightedFreePathAverage (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ} (hw : Measurable w)
    {g : Configuration b → ℂ} (hg : Measurable g) : Measurable (weightedFreePathAverage b t w g) := by
  have hΦ : Measurable (fun p : ConfigurationPath b.particles b.side ↦ (w p : ℂ) * g (p 1)) :=
    (Complex.continuous_ofReal.measurable.comp hw).mul (hg.comp (continuous_eval_const (1 : Time)).measurable)
  exact (hΦ.comp (freeTrajectory_continuous b.particles b.side t).measurable).stronglyMeasurable.integral_prod_left'.measurable

theorem norm_weightedFreePathAverage_le (b : Box) (t : ℝ) {w : ConfigurationPath b.particles b.side → ℝ}
    (hw : ∀ ω, |w ω| ≤ 1) {g : Configuration b → ℂ} {C : ℝ} (hg : ∀ X, ‖g X‖ ≤ C)
    (X : Configuration b) : ‖weightedFreePathAverage b t w g X‖ ≤ C := by
  simpa only [weightedFreePathAverage, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := coordinateWiener b.particles) (Eventually.of_forall (fun u ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hg _)))

set_option maxHeartbeats 650000 in
/-- Split the average when its weight factors across the two time intervals. -/
theorem weightedFreePathAverage_split (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (w : ConfigurationPath b.particles b.side → ℝ) {ws wt : ConfigurationPath b.particles b.side → ℝ}
    (hsM : Measurable ws) (htM : Measurable wt) (hsB : ∀ ω, |ws ω| ≤ 1) (htB : ∀ ω, |wt ω| ≤ 1)
    (hw : ∀ ω, w ω = ws (configurationPrefix b.particles b.side (splitTime s t hs ht) ω) *
      wt (configurationSuffix b.particles b.side (splitTime s t hs ht) ω))
    {g : Configuration b → ℂ} (hg : Measurable g) {C : ℝ} (hgC : ∀ X, ‖g X‖ ≤ C)
    (X : Configuration b) :
    weightedFreePathAverage b (s + t) w g X =
      weightedFreePathAverage b s ws (weightedFreePathAverage b t wt g) X := by
  let u := splitTime s t hs ht
  let P := ConfigurationPath b.particles b.side
  let Φ (p : P × P) := (ws p.1 : ℂ) * ((wt p.2 : ℂ) * g (p.2 1))
  let F (p : CoordinatePaths b.particles × CoordinatePaths b.particles) :=
    let ω := freeTrajectory b.particles b.side s p.1 X
    Φ (ω, freeTrajectory b.particles b.side t p.2 (ω 1))
  have hEnd : Measurable (fun ω : P ↦ ω 1) := (continuous_eval_const (1 : Time)).measurable
  have hΦ : Measurable Φ := by
    have h₁ : Measurable (fun p : P × P ↦ (ws p.1 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp hsM).comp measurable_fst
    have h₂ : Measurable (fun p : P × P ↦ (wt p.2 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp htM).comp measurable_snd
    exact h₁.mul (h₂.mul ((hg.comp hEnd).comp measurable_snd))
  have hm : Measurable F := hΦ.comp (split_fixedTrajectory_measurable b.particles b.side s t X)
  have hBound (p : P × P) : ‖Φ p‖ ≤ C := by
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hsB _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (htB _)).trans (hgC _))
  have hi : Integrable F ((coordinateWiener b.particles).prod (coordinateWiener b.particles)) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall (fun _ ↦ hBound _))
  have hsplit := coordinateSplit_preserving b.particles u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
  calc
    _ = ∫ w', F (fun p ↦ normalizedPrefix u (w' p), fun p ↦ normalizedSuffix u (w' p))
        ∂coordinateWiener b.particles := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w' ↦ by
        let ω := freeTrajectory b.particles b.side (s + t) w' X
        have hLast : configurationSuffix b.particles b.side u ω 1 = ω 1 := by
          simp only [configurationSuffix, ContinuousMap.comp_apply, suffixTime_one]
        change (w ω : ℂ) * g (ω 1) = _
        calc
          _ = Φ (configurationPrefix b.particles b.side u ω, configurationSuffix b.particles b.side u ω) := by
            dsimp only [Φ]
            rw [hw, Complex.ofReal_mul, hLast, mul_assoc]
          _ = _ := congrArg Φ (split_fixedTrajectory b.particles b.side s t hs ht w' X))
    _ = ∫ p, F p ∂(coordinateWiener b.particles).prod (coordinateWiener b.particles) := by
      rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable hm.aestronglyMeasurable]
    _ = ∫ w', ∫ w'', F (w', w'') ∂coordinateWiener b.particles ∂coordinateWiener b.particles :=
      integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w' ↦ by
        dsimp only [F, Φ, weightedFreePathAverage]
        rw [integral_const_mul])

end
end BoseEinstein

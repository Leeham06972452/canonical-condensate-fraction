import OAI.Analysis.HardSphere.Bridges.BridgeResidual
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Positive bridge confinement probability

A centered Gaussian process has positive mass in every sup norm ball
around zero. This provides a uniform probability for the bridge
fluctuation used in a confined cube.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem centeredGaussian_measure_ball_zero_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
    (hμ : (∫ x : E, x ∂μ) = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball 0 r) := by
  let u := TopologicalSpace.denseSeq E
  have hu := TopologicalSpace.denseRange_denseSeq E
  have hcover : (⋃ n : ℕ, Metric.ball (u n) (r / 4)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, ⟨z, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.mp (hu x) (r / 4) (by positivity)
    refine mem_iUnion.mpr ⟨z, ?_⟩
    change dist x (u z) < r / 4
    exact hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ (Metric.ball (u n) (r / 4)) := by
    by_contra! h
    have hz : μ (⋃ n : ℕ, Metric.ball (u n) (r / 4)) = 0 :=
      measure_iUnion_null (fun n ↦ le_antisymm (h n) bot_le)
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
  let R : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (Real.pi / 4)
  let F (p : E × E) := (R p).2
  have hR : (μ.prod μ).map R = μ.prod μ :=
    IsGaussian.map_rotation_eq_self hμ (Real.pi / 4)
  have hF : (μ.prod μ).map F = μ := by
    change (μ.prod μ).map (Prod.snd ∘ R) = μ
    rw [← Measure.map_map measurable_snd R.continuous.measurable, hR,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hFm : Measurable F := R.continuous.measurable.snd
  let B := Metric.ball (u n) (r / 4)
  have hsub : B ×ˢ B ⊆ F ⁻¹' Metric.ball 0 r := by
    intro p hp
    have h1 := hp.1
    have h2 := hp.2
    change dist p.1 (u n) < r / 4 at h1
    change dist p.2 (u n) < r / 4 at h2
    have hd : ‖p.2 - p.1‖ < r / 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle p.2 (u n) p.1, dist_comm (u n) p.1]
    have hcoef : Real.sqrt 2 / 2 ≤ 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]
    change dist (F p) 0 < r
    rw [dist_zero_right]
    change ‖(R p).2‖ < r
    simp only [R, ContinuousLinearMap.rotation_apply, Real.sin_pi_div_four, Real.cos_pi_div_four]
    rw [add_comm, neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans_lt (by linarith)
  rw [← hF, Measure.map_apply hFm Metric.isOpen_ball.measurableSet]
  exact (by rw [Measure.prod_prod]; exact ENNReal.mul_pos hn.ne' hn.ne' :
    0 < (μ.prod μ) (B ×ˢ B)).trans_le (measure_mono hsub)

theorem bridgeLaw_measure_ball_zero_pos {r : ℝ} (hr : 0 < r) :
    0 < bridgeLaw (Metric.ball (0 : C(Time, ℝ)) r) := by
  apply centeredGaussian_measure_ball_zero_pos (μ := bridgeLaw) _ hr
  ext s
  let L : C(Time, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
  change L (∫ f : C(Time, ℝ), f ∂bridgeLaw) = 0
  rw [← L.integral_comp_comm (φ := fun f : C(Time, ℝ) ↦ f) (IsGaussian.integrable_id (μ := bridgeLaw))]
  have hmap :
      bridgeLaw.map (fun f : C(Time, ℝ) ↦ f s) =
        gaussianReal 0 (Real.toNNReal ((s : ℝ) - (s : ℝ) ^ 2)) := by
    rw [bridgeLaw, Measure.map_map (continuous_eval_const s).measurable measurable_bridge]
    exact (bridge_eval_law s).map_eq
  change (∫ f : C(Time, ℝ), f s ∂bridgeLaw) = 0
  rw [← integral_map (φ := fun f : C(Time, ℝ) ↦ f s)
      (μ := bridgeLaw) (f := fun x : ℝ ↦ x) (continuous_eval_const s).measurable.aemeasurable (by fun_prop), hmap]
  exact integral_id_gaussianReal

end
end BoseEinstein

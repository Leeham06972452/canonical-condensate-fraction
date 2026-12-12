import BoseEinstein.Model
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The local coherent scattering limit

Shrinking the shell sends its average to the field value at the selected
partner. The exclusion volume shrinks to zero, and Fatou's lemma gives
the quartic lower bound without requiring a fourth moment in advance.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- Averaging a continuous field over probability measures supported in
shrinking neighborhoods of the origin recovers the field at the origin. -/
theorem tendsto_scatteringAverage_of_shrinking_support {ν : ℕ → Measure Position}
    [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hSupp : ∀ n, ∀ᵐ x ∂ν n, x ∈ closedBall (0 : Position) (r n))
    {φ : Position → ℂ} (hφ : Continuous φ) :
    Tendsto (fun n ↦ ∫ x, φ x ∂ν n) atTop (𝓝 (φ 0)) := by
  have hInt (n : ℕ) : Integrable φ (ν n) := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Position) (r n)).image hφ).isBounded.exists_norm_le
    refine (integrable_const C).mono' hφ.aestronglyMeasurable ?_
    filter_upwards [hSupp n] with x hx
    exact hC (φ x) (mem_image_of_mem φ hx)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hφ.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_order.1 hr).2 δ hδ] with n hn
  have hBound : ∀ᵐ x ∂ν n, ‖φ x - φ 0‖ ≤ ε / 2 := by
    filter_upwards [hSupp n] with x hx
    rw [← dist_eq_norm]
    exact (hNear ((mem_closedBall.mp hx).trans_lt hn)).le
  have h := norm_integral_le_of_norm_le_const hBound
  simp only [integral_sub (hInt n) (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one] at h
  exact (show dist (∫ x, φ x ∂ν n) (φ 0) ≤ ε / 2 by rwa [dist_eq_norm]).trans_lt (half_lt_self hε)

/-- The excluded mass in the coherent void probability goes to zero. -/
theorem tendsto_scatteringExclusionMass {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {φ : Position → ℂ} (hφ : Continuous φ) :
    Tendsto (fun n ↦ ∫ x in closedBall (0 : Position) (2 * r n), ‖φ x‖ ^ 2) atTop (𝓝 0) := by
  let g (x : Position) := ‖φ x‖ ^ 2
  let G (n : ℕ) := (closedBall (0 : Position) (2 * r n)).indicator g
  let bound := (closedBall (0 : Position) 2).indicator g
  have hg : Continuous g := hφ.norm.pow 2
  have hBound : Integrable bound := by
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Position) 2))
  have hG : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (G n) :=
    Eventually.of_forall fun n ↦ (hg.measurable.indicator measurableSet_closedBall).aestronglyMeasurable
  have hDom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x : Position, ‖G n x‖ ≤ bound x := by
    filter_upwards [(tendsto_order.1 hr).2 1 zero_lt_one] with n hn
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ closedBall (0 : Position) (2 * r n)
    · have hx' := closedBall_subset_closedBall (show 2 * r n ≤ 2 by linarith only [hn]) hx
      simp only [G, bound, indicator_of_mem hx, indicator_of_mem hx', g,
        Real.norm_of_nonneg (sq_nonneg ‖φ x‖), le_refl]
    · change ‖((closedBall (0 : Position) (2 * r n)).indicator g) x‖ ≤ bound x
      rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hLim : ∀ᵐ x : Position, Tendsto (fun n ↦ G n x) atTop (𝓝 0) := by
    have hne : ∀ᵐ x : Position, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : Position))
    filter_upwards [hne] with x hx
    have hPos : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hr).2 (‖x‖ / 2) (half_pos hPos)] with n hn
    have hx' : x ∉ closedBall (0 : Position) (2 * r n) := by
      rw [mem_closedBall, dist_zero_right, not_le]
      linarith only [hn]
    exact (indicator_of_notMem hx' g).symm
  simpa only [G, integral_indicator measurableSet_closedBall, integral_zero] using
    tendsto_integral_filter_of_dominated_convergence bound hG hDom hBound hLim

/-- The term in the coherent isolated-partner formula, evaluated at the origin. -/
def coherentIsolationWeight (ν : Measure Position) (l : ℝ) (φ : Position → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖φ 0‖ ^ 2 * ‖∫ x, φ x ∂ν‖ ^ 2 *
    Real.exp (-(∫ x in closedBall (0 : Position) (2 * l), ‖φ x‖ ^ 2)))

theorem measurable_coherentIsolationWeight {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Position) [SFinite ν] (l : ℝ) {φ : Ω → Position → ℂ}
    (hφ : Measurable (fun p : Ω × Position ↦ φ p.1 p.2)) :
    Measurable (fun ω ↦ coherentIsolationWeight ν l (φ ω)) := by
  have hEval : Measurable (fun ω ↦ φ ω 0) := hφ.comp (measurable_id.prodMk measurable_const)
  have hAvg : Measurable (fun ω ↦ ∫ x, φ ω x ∂ν) :=
    (hφ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hMass : Measurable (fun ω ↦ ∫ x in closedBall (0 : Position) (2 * l), ‖φ ω x‖ ^ 2) :=
    ((hφ.norm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (closedBall (0 : Position) (2 * l)))).measurable
  exact (((hEval.norm.pow_const 2).mul (hAvg.norm.pow_const 2)).mul hMass.neg.exp).ennreal_ofReal

/-- The expectations of the coherent isolated-partner term control the
quartic moment at the origin in the shrinking-shell limit. -/
theorem lintegral_quartic_le_liminf_coherentIsolationWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (φ : Ω → Position → ℂ) {ν : ℕ → Measure Position}
    [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hSupp : ∀ n, ∀ᵐ x ∂ν n, x ∈ closedBall (0 : Position) (r n))
    (hCont : ∀ᵐ ω ∂μ, Continuous (φ ω))
    (hMeas : ∀ n, AEMeasurable (fun ω ↦ coherentIsolationWeight (ν n) (r n) (φ ω)) μ) :
    (∫⁻ ω, ENNReal.ofReal (‖φ ω 0‖ ^ 4) ∂μ) ≤
      liminf (fun n ↦ ∫⁻ ω, coherentIsolationWeight (ν n) (r n) (φ ω) ∂μ) atTop := by
  have hLim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ coherentIsolationWeight (ν n) (r n) (φ ω))
      atTop (𝓝 (ENNReal.ofReal (‖φ ω 0‖ ^ 4))) := by
    filter_upwards [hCont] with ω hφ
    have hAvg := (tendsto_scatteringAverage_of_shrinking_support hr hSupp hφ).norm.pow 2
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_scatteringExclusionMass hr hφ).neg
    have hConst : Tendsto (fun _ : ℕ ↦ ‖φ ω 0‖ ^ 2) atTop (𝓝 (‖φ ω 0‖ ^ 2)) := tendsto_const_nhds
    have h := (hConst.mul hAvg).mul hExp
    have hPow : ‖φ ω 0‖ ^ 2 * ‖φ ω 0‖ ^ 2 = ‖φ ω 0‖ ^ 4 := by ring
    simpa only [coherentIsolationWeight, neg_zero, Real.exp_zero, mul_one, hPow, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  calc
    _ = ∫⁻ ω, liminf (fun n ↦ coherentIsolationWeight (ν n) (r n) (φ ω)) atTop ∂μ :=
      lintegral_congr_ae (hLim.mono fun _ h ↦ h.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' hMeas

end
end BoseEinstein

import BoseEinstein.LocalExchangeOutputMarginalTests

/-!
# Bounded position observables of the reduced state
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem exchangePositionIntegrable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    (v : Lp ℂ 2 m) {c : Z → ℝ} (hc : Measurable c) {M : ℝ}
    (h0 : ∀ z, 0 ≤ c z) (hM : ∀ z, c z ≤ M) :
    Integrable (fun z ↦ c z * ‖v z‖ ^ 2) m := by
  have h := (Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  refine (h.const_mul M).mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (h0 z) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM z) (sq_nonneg _))

omit [IsFiniteMeasure μ] in
private theorem inner_boundedRealMultiplication_re (c : X → ℝ)
    (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (v : Lp ℂ 2 μ) :
    (⟪v, boundedRealMultiplication c hc v⟫_ℂ).re = ∫ x, c x * ‖v x‖ ^ 2 ∂μ := by
  rw [L2.inner_def]
  change RCLike.re (∫ x, ⟪v x, boundedRealMultiplication c hc v x⟫_ℂ ∂μ) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) v (boundedRealMultiplication c hc v))]
  apply integral_congr_ae
  filter_upwards [boundedRealMultiplication_ae c hc v] with x hx
  change (⟪v x, boundedRealMultiplication c hc v x⟫_ℂ).re = _
  rw [RCLike.inner_apply, hx, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

set_option maxHeartbeats 850000 in
/-- Bounded nonnegative position multipliers evaluate the integrated
position law of the same reduced state used for the quadratic-form tests. -/
theorem localExchangeOutputMarginal_position [Countable I] [Countable J]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) {c : X → ℝ} (hc : Measurable c)
    (hcLp : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) {M : ℝ}
    (h0 : ∀ x, 0 ≤ c x) (hM : ∀ x, c x ≤ M) :
    (localExchangeOutputMarginal B f (boundedRealMultiplication c hcLp)).re =
      ∫ p : X × Y, c p.1 * ‖f p‖ ^ 2 ∂μ.prod ν := by
  let v (j : J) := localExchangeOutputColumn f (B j)
  let F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := boundedRealMultiplication c hcLp
  let g (j : J) := ∫ x, c x * ‖v j x‖ ^ 2 ∂μ
  let M₀ := ∫ p : X × Y, c p.1 * ‖f p‖ ^ 2 ∂μ.prod ν
  have hS : Summable (fun j ↦ ⟪v j, F (v j)⟫_ℂ) := by
    apply Summable.of_norm_bounded
      ((hasSum_localExchangeOutputColumn_norm_sq A B f).summable.mul_left ‖F‖)
    intro j
    calc
      _ ≤ ‖v j‖ * ‖F (v j)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v j‖ * (‖F‖ * ‖v j‖) :=
        mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)
      _ = ‖F‖ * ‖v j‖ ^ 2 := by ring
  have hEval (j : J) : (⟪v j, F (v j)⟫_ℂ).re = g j :=
    inner_boundedRealMultiplication_re c hcLp (v j)
  have hgS : Summable g := (hS.hasSum.mapL Complex.reCLM).summable.congr hEval
  have hg0 (j : J) : 0 ≤ g j :=
    integral_nonneg (fun x ↦ mul_nonneg (h0 x) (sq_nonneg _))
  have hM₀ : 0 ≤ M₀ := integral_nonneg (fun p ↦ mul_nonneg (h0 p.1) (sq_nonneg _))
  have hEq : (∑' j, g j) = M₀ := by
    suffices h : ENNReal.ofReal (∑' j, g j) = ENNReal.ofReal M₀ by
      simpa only [ENNReal.toReal_ofReal (tsum_nonneg hg0), ENNReal.toReal_ofReal hM₀] using
        congrArg ENNReal.toReal h
    rw [ENNReal.ofReal_tsum_of_nonneg hg0 hgS]
    have hRow (j : J) : ENNReal.ofReal (g j) =
        ∫⁻ x, ENNReal.ofReal (c x) * ‖v j x‖ₑ ^ 2 ∂μ := by
      unfold g
      rw [ofReal_integral_eq_lintegral_ofReal (exchangePositionIntegrable (v j) hc h0 hM)
        (Eventually.of_forall (fun x ↦ mul_nonneg (h0 x) (sq_nonneg _)))]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_mul (h0 x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hRow]
    unfold M₀
    have hInt : Integrable (fun p : X × Y ↦ c p.1 * ‖f p‖ ^ 2) (μ.prod ν) :=
      exchangePositionIntegrable f (hc.comp measurable_fst)
        (fun p : X × Y ↦ h0 p.1) (fun p : X × Y ↦ hM p.1)
    rw [lintegral_localExchangeOutputMarginal_position B f hc.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall (fun p ↦ mul_nonneg (h0 p.1) (sq_nonneg _)))]
    apply lintegral_congr
    intro p
    rw [ENNReal.ofReal_mul (h0 p.1), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [localExchangeOutputMarginal_apply A]
  change Complex.reCLM (∑' j, ⟪v j, F (v j)⟫_ℂ) = _
  rw [Complex.reCLM.map_tsum hS]
  simpa only [Complex.reCLM_apply, hEval, M₀] using hEq

end
end BoseEinstein


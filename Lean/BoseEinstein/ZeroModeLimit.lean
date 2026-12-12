import BoseEinstein.CriticalTemperature

/-!
# The zero mode and the dilute critical temperatures

The mean-square limit gives the zero-mode mean bound used below the
ideal temperature in Corollary 2.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

private theorem integrable_zeroModeFunction {N : ℕ} (P : ProbabilityMeasure (Occupation N))
    {f : Occupation N → ℝ} {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C) :
    Integrable f (P : Measure (Occupation N)) :=
  (integrable_const C).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ h)

theorem idealFraction_le_mean_zero_add_of_square_bound (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (b : Box) (T : Temperature) {ε : ℝ} (hε : 0 < ε)
    (h : meanSquareError law ρ b T 0 ≤ ε ^ 2) :
    idealFraction ρ T ≤ meanFraction law b T 0 + ε := by
  let μ : Measure (Occupation b.particles) := law b T
  let c := idealFraction ρ T
  let Y (n : Occupation b.particles) := n.fraction b.side 0
  have hc₀ := idealFraction_nonneg ρ T
  have hc₁ := idealFraction_le_one hρ T
  have hY : Integrable Y μ := integrable_zeroModeFunction (law b T) (C := 1) (fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (n.fraction_nonneg _ _)]
    exact n.fraction_le_one _ _)
  have hsq : Integrable (fun n ↦ (Y n - c) ^ 2) μ :=
    integrable_zeroModeFunction (law b T) (C := 1) (fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [Y, c, Occupation.cutoffError, max_self] using
        n.cutoffError_le_one b.side 0 hc₀ hc₁)
  have hleft : Integrable (fun n ↦ (2 * ε) * (c - Y n)) μ :=
    ((integrable_const c).sub hY).const_mul _
  have hright : Integrable (fun n ↦ ε ^ 2 + (Y n - c) ^ 2) μ := (integrable_const _).add hsq
  have hbound := integral_mono hleft hright (fun n ↦ by nlinarith [sq_nonneg (Y n - c + ε)])
  rw [integral_const_mul, integral_sub (integrable_const _) hY, integral_add (integrable_const _) hsq] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  have heq : (∫ n, (Y n - c) ^ 2 ∂μ) = meanSquareError law ρ b T 0 := by
    simp only [meanSquareError, Occupation.cutoffError, max_self, Y, μ, c]
  rw [heq] at hbound
  change 2 * ε * (idealFraction ρ T - meanFraction law b T 0) ≤
    ε ^ 2 + meanSquareError law ρ b T 0 at hbound
  have hpos : 0 < 2 * ε := by positivity
  have hc : idealFraction ρ T - meanFraction law b T 0 ≤ ε :=
    (mul_le_mul_iff_of_pos_left hpos).1 (by nlinarith)
  linarith

theorem zeroModeLowerEstimate_of_canonicalCondensateLimit (law : OccupationLaw)
    (hmain : CanonicalCondensateLimit law) : ZeroModeLowerEstimate law := by
  intro ε hε
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), uniformError law ρ < ε ^ 2 :=
    (tendsto_order.1 hmain).2 _ (sq_pos_of_pos hε)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hsmall] with ρ hρ h
  intro T
  have hρ' := (show 0 < ρ from hρ).le
  have hz : thermodynamicError law ρ T 0 ≤ cutoffLimitError law ρ T :=
    le_ciInf (fun κ : PositiveCutoff ↦ thermodynamicError_mono law hρ' T le_rfl κ.property.le)
  have hlim := ((hz.trans (cutoffLimitError_le_uniformError law hρ' T)).trans_lt h)
  have he : ∀ᶠ b in thermodynamic ρ, meanSquareError law ρ b T 0 < ε ^ 2 :=
    eventually_lt_of_limsup_lt hlim
      (isBoundedUnder_of ⟨1, fun b ↦ meanSquareError_le_one law hρ' b T 0⟩)
  exact he.mono (fun b hb ↦ idealFraction_le_mean_zero_add_of_square_bound law hρ' b T hε hb.le)

theorem tendsto_criticalTemperature_ratios_of_canonicalCondensateLimit (law : OccupationLaw)
    (hmain : CanonicalCondensateLimit law) (hnormal : NormalPhaseCountEstimate law) :
    Tendsto (fun ρ ↦ lowerCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ ↦ upperCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) :=
  tendsto_criticalTemperature_ratios law (zeroModeLowerEstimate_of_canonicalCondensateLimit law hmain) hnormal

end
end BoseEinstein

import BoseEinstein.CanonicalTerminalDistinctShortCycleRealMoment

/-! # Short-cycle concentration for the physical canonical law -/
namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal
open private integrable_canonicalTerminalDistinctShortCyclePairs from
  BoseEinstein.CanonicalTerminalDistinctShortCycleRealMoment

noncomputable section

/-- Actual short-cycle count and its distinct-cycle moment give the centered
second-moment bound on any measurable terminal region of positive volume. -/
theorem canonicalTerminalShortCycleMass_centeredSecondMoment_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hvol : 0 < (volume : Measure (Torus b.side)).real A)
    (P : ℕ) (a : ℕ → ℝ) (thermal : ℝ) (ha : ∀ n < min b.particles P, 0 ≤ a n)
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let μ := canonicalLoopMeasure b v T
    let c := canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P})
    let V := (volume : Measure (Torus b.side)).real A
    let activity := ∑ n ∈ Finset.range (min b.particles P), a n *
      (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal
    let mean := (∫ p, c p ∂μ) / V
    (∫ p, (c p / V - thermal) ^ 2 ∂μ) ≤
      activity ^ 2 + ((P : ℝ) / V) * mean - 2 * thermal * mean + thermal ^ 2 := by
  intro μ c V activity mean
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let distinct (p : CanonicalLoopSample b) : ℝ := canonicalTerminalDistinctShortCyclePairs b A P p
  have hc := canonicalTerminalCount_integrable b A hA
    (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P}) μ
  have hcsq : Integrable (fun p ↦ c p ^ 2) μ := by
    refine (integrable_const ((b.particles : ℝ) ^ 2)).mono' (hc.aestronglyMeasurable.pow 2) ?_
    filter_upwards with p
    simp only [Real.norm_of_nonneg (sq_nonneg _), c, canonicalTerminalCount_shortCycle_eq_card]
    gcongr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)
  have hPoint (p : CanonicalLoopSample b) : c p ^ 2 ≤ distinct p + (P : ℝ) * c p := by
    simp only [c, canonicalTerminalCount_shortCycle_eq_card, distinct, canonicalTerminalDistinctShortCyclePairs]
    exact_mod_cast terminalShortCycleLabels_card_sq_le p.1
      (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P
  have hTwo : (∫ p, distinct p ∂μ) ≤ V ^ 2 * activity ^ 2 := by
    rw [← mul_pow]
    exact integral_canonicalTerminalDistinctShortCyclePairs_le b v T hZ hA P a ha hRatio
  exact terminalShortCycleMass_centeredSecondMoment_le μ c distinct hvol hc hcsq
    (integrable_canonicalTerminalDistinctShortCyclePairs b hA P μ) hPoint hTwo

end
end BoseEinstein

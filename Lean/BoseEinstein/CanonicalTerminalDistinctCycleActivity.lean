import BoseEinstein.CanonicalTerminalDistinctShortCycleMoment
import BoseEinstein.LongProbePartitionRatio
import BoseEinstein.NormalCycleRatios

/-! # Canonical activity bounds for distinct short cycles -/
namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- An exponential bound for the ratio after a total removal yields the
product activity bound for the two individually constrained cycle lengths. -/
theorem lintegral_canonicalTerminalDistinctShortCyclePairs_le_of_removalRate
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (P : ℕ) (μ : ℝ)
    (hRatio : ∀ k ≤ min b.particles (2 * P),
      interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
        interactionPartitionFunction b v T ≤ Real.exp (T.val⁻¹ * μ * k)) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞)
        ∂canonicalLoopMeasure b v T) ≤
      (∑ n ∈ Finset.range (min b.particles P),
        ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * (n + 1 : ℕ))) * closedTerminalReturn b.side A t n) ^ 2 := by
  apply lintegral_canonicalTerminalDistinctShortCyclePairs_le b v T hZ hA P
  intro n hn m hm hfit
  let k := (n + 1) + (m + 1)
  have hnN := lt_of_lt_of_le hn (min_le_left b.particles P)
  have hnP := lt_of_lt_of_le hn (min_le_right b.particles P)
  have hmP := lt_of_lt_of_le hm (min_le_right b.particles P)
  have hk : k ≤ min b.particles (2 * P) := by
    dsimp only [k]
    exact le_min (by omega) (by omega)
  rw [Nat.sub_sub, ← ENNReal.ofReal_div_of_pos hZ,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  convert hRatio k hk using 2
  simp only [k, Nat.cast_add]
  ring

/-- The checked adjacent-free-energy bounds may be applied over the same
total removal window as the distinct-cycle count. -/
theorem lintegral_canonicalTerminalDistinctShortCyclePairs_le_of_adjacentFreeEnergy
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (P : ℕ) (lower upper : ℝ)
    (hAdjacent : ∀ i, b.particles - 2 * P ≤ i → i < b.particles →
      lower ≤ adjacentDifference (fun n ↦ canonicalFreeEnergy (b.withParticles n) v T) i ∧
      adjacentDifference (fun n ↦ canonicalFreeEnergy (b.withParticles n) v T) i ≤ upper) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞)
        ∂canonicalLoopMeasure b v T) ≤
      (∑ n ∈ Finset.range (min b.particles P),
        ENNReal.ofReal (Real.exp (T.val⁻¹ * upper * (n + 1 : ℕ))) * closedTerminalReturn b.side A t n) ^ 2 := by
  apply lintegral_canonicalTerminalDistinctShortCyclePairs_le_of_removalRate b v T hZ hA P upper
  intro k hk
  have hkN := le_trans hk (min_le_left b.particles (2 * P))
  have hkP := le_trans hk (min_le_right b.particles (2 * P))
  have hFull : 0 < interactionPartitionFunction (b.withParticles b.particles) v T := by
    cases b
    exact hZ
  have hBath := interactionPartitionFunction_nonneg (b.withParticles (b.particles - k)) v T
  rcases hBath.eq_or_lt with hEq | hPos
  · rw [← hEq, zero_div]
    exact Real.exp_nonneg _
  have hEst := (canonical_partitionRatio_bounds_of_adjacentFreeEnergy b v T hkN hPos hFull
    (fun i hi htop ↦ hAdjacent i (le_trans (Nat.sub_le_sub_left hkP _) hi) htop)).2
  have hSame : b.withParticles b.particles = b := by cases b; rfl
  rw [hSame, mul_right_comm T.val⁻¹] at hEst
  exact hEst

end
end BoseEinstein

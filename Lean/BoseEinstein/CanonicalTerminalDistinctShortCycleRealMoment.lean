import BoseEinstein.CanonicalTerminalDistinctShortCycleMoment

/-! # Real second-moment bounds for distinct short cycles -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal
open private ofNat_canonicalTerminalDistinctShortCyclePairs from BoseEinstein.CanonicalTerminalDistinctShortCycleMoment

noncomputable section

private theorem integrable_canonicalTerminalDistinctShortCyclePairs
    (b : Box) {A : Set (Torus b.side)} (hA : MeasurableSet A) (P : ℕ)
    (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] :
    Integrable (fun p ↦ (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ)) μ := by
  let R := Finset.range (min b.particles P)
  have hM : Measurable (fun p ↦ (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞)) := by
    simp_rw [ofNat_canonicalTerminalDistinctShortCyclePairs]
    exact Finset.measurable_fun_sum R fun n _ ↦ Finset.measurable_fun_sum R fun m _ ↦
      measurable_closedTerminalDistinctPairLengthWeight b hA (n + 1) (m + 1)
  refine (integrable_const ((b.particles : ℝ) ^ 2)).mono' ?_ ?_
  · simpa only [ENNReal.toReal_natCast] using hM.ennreal_toReal.aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast show canonicalTerminalDistinctShortCyclePairs b A P p ≤ b.particles ^ 2 from by
      let s := terminalShortCycleLabels p.1 (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P
      change (∑ i ∈ s, (s.filter fun j ↦ ¬ p.1.SameCycle i j).card) ≤ b.particles ^ 2
      have hCard : s.card ≤ b.particles := by simpa using Finset.card_le_univ s
      calc
        _ ≤ ∑ _i ∈ s, b.particles := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (s.filter fun j ↦ ¬ p.1.SameCycle i j)
        _ = s.card * b.particles := by simp
        _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hCard

/-- The real-valued distinct-cycle second moment with the terminal volume
explicit. For the exponential partition-ratio comparison, take `a n` to
be the activity factor for a cycle of length `n + 1`. -/
theorem integral_canonicalTerminalDistinctShortCyclePairs_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (P : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n < min b.particles P, 0 ≤ a n)
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    (∫ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ) ∂canonicalLoopMeasure b v T) ≤
      ((volume : Measure (Torus b.side)).real A *
        ∑ n ∈ Finset.range (min b.particles P), a n *
          (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ^ 2 := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let t := T.val⁻¹ / 2
  let R := Finset.range (min b.particles P)
  let W (n : ℕ) := ENNReal.ofReal (a n) * closedTerminalReturn b.side A t n
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have haENN (n) (hn : n < min b.particles P) (m) (hm : m < min b.particles P)
      (hfit : m + 1 ≤ b.particles - (n + 1)) :
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (a n) * ENNReal.ofReal (a m) := by
    rw [← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_mul (ha n hn)]
    exact ENNReal.ofReal_le_ofReal (hRatio n hn m hm hfit)
  have hUpper := lintegral_canonicalTerminalDistinctShortCyclePairs_le b v T hZ hA P
    (fun n ↦ ENNReal.ofReal (a n)) haENN
  have hInt := integrable_canonicalTerminalDistinctShortCyclePairs b hA P μ
  have hIntegral := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun p ↦ Nat.cast_nonneg (canonicalTerminalDistinctShortCyclePairs b A P p))
  have hFinite (n : ℕ) (_ : n ∈ R) : W n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
      (freeTorusHeatKernel_ne_top b.side (mul_pos (by positivity) (mul_pos (by norm_num) ht)) 0 0))
  have hSum : (∑ n ∈ R, W n).toReal = (volume : Measure (Torus b.side)).real A *
      ∑ n ∈ R, a n * (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal := by
    rw [ENNReal.toReal_sum hFinite, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hTime : 2 * t = T.val⁻¹ := by dsimp [t]; ring
    rw [show W n = ENNReal.ofReal (a n) * closedTerminalReturn b.side A t n from rfl, closedTerminalReturn,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha n (Finset.mem_range.mp hn)), ENNReal.toReal_mul, hTime]
    exact mul_left_comm _ _ _
  have hBound := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr hFinite)) hUpper
  rw [show (∫⁻ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ) ∂μ) from by
        simpa only [ENNReal.ofReal_natCast] using hIntegral.symm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _), ENNReal.toReal_pow, hSum] at hBound
  exact hBound

end
end BoseEinstein

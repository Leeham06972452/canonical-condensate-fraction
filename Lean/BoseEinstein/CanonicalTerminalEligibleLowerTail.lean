import BoseEinstein.CanonicalTerminalLongMarkMass
import BoseEinstein.MarkedSegmentEligibleLowerTail

/-! The eligible-mark lower tail on the actual canonical closed path law. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open BoseEinstein.MarkedSegment
open scoped ENNReal
open private measurable_canonicalTerminalEligibleCount not_pow_apply_eq_of_lt_rootedCycleLength
  from BoseEinstein.CanonicalTerminalLongMarkMass
open private measurable_canonicalPhaseZeroPosition from BoseEinstein.CanonicalTerminalCountMean

noncomputable section

theorem canonicalTerminalEligibleCount_eq_card (b : Box) (A : Set (Torus b.side))
    (Q P : ℕ) (p : CanonicalMarkedLoopSample b) :
    canonicalTerminalEligibleCount b A Q P p =
      (eligibleCenters p.1.1 P (canonicalTerminalLongLabels b A Q p.1) p.2).card := by
  simp [canonicalTerminalEligibleCount, eligibleCenters, Set.indicator]

/-- Separate the unmarked long-cycle occupation lower tail from the
conditional Bernoulli eligibility fluctuation. The event and the
unmarked error use the normalized, interacting canonical laws. -/
theorem canonicalMarkedLoop_measure_eligibleCount_lowerTail (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {P Q : ℕ} (hPQ : P ≤ Q)
    (α : Set.Icc (0 : ℝ) 1) (hαP : 4 * (P : ℝ) * (α : ℝ) ≤ 1 / 2) (m : ℝ) :
    canonicalMarkedLoopMeasure b v T α {p | canonicalTerminalEligibleCount b A Q P p ≤ m / 20} ≤
      canonicalLoopMeasure b v T {p | (α : ℝ) * (canonicalTerminalLongLabels b A Q p).card < m} +
      ENNReal.ofReal (Real.exp (-m / 80)) := by
  let μ := canonicalLoopMeasure b v T
  let η := markLaw (ι := Fin b.particles) α
  let C := canonicalTerminalLongLabels b A Q
  let E : Set (CanonicalMarkedLoopSample b) := {p | canonicalTerminalEligibleCount b A Q P p ≤ m / 20}
  let F : Set (CanonicalLoopSample b) := {p | (α : ℝ) * (C p).card < m}
  let ε := ENNReal.ofReal (Real.exp (-m / 80))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_canonicalTerminalEligibleCount b hA Q P) measurable_const
  have hCard : Measurable (fun p ↦ ((C p).card : ℝ)) := by
    simp_rw [C, canonicalTerminalLongLabels_card_eq]
    apply Finset.measurable_fun_sum
    intro j _
    exact measurable_const.indicator ((measurable_canonicalPhaseZeroPosition b j hA).inter
      (measurable_fst MeasurableSet.of_discrete))
  have hF : MeasurableSet F := measurableSet_lt (hCard.const_mul (α : ℝ)) measurable_const
  change (μ.prod η) E ≤ μ F + ε
  rw [Measure.prod_apply hE]
  have hBound (p : CanonicalLoopSample b) :
      η (Prod.mk p ⁻¹' E) ≤ F.indicator (fun _ ↦ (1 : ℝ≥0∞)) p + ε := by
    by_cases hp : p ∈ F
    · rw [Set.indicator_of_mem hp]
      exact (prob_le_one (μ := η)).trans (le_add_right le_rfl)
    have hm : m ≤ (α : ℝ) * (C p).card := le_of_not_gt hp
    have hLong (x : Fin b.particles) (hx : x ∈ C p) (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ P) :
        (p.1 ^ k) x ≠ x := by
      have hQ := (Finset.mem_filter.mp hx).2.2
      exact not_pow_apply_eq_of_lt_rootedCycleLength p.1 x hk₀ ((hk.trans hPQ).trans_lt hQ)
    rw [Set.indicator_of_notMem hp, zero_add]
    have h := markLaw_real_eligibleCenters_lowerTail α p.1 P (C p) hαP hLong hm
    rw [ENNReal.le_ofReal_iff_toReal_le ((prob_le_one (μ := η)).trans_lt ENNReal.one_lt_top).ne
      (Real.exp_nonneg _)]
    simpa only [E, C, η, canonicalTerminalEligibleCount_eq_card, Measure.real,
      Set.preimage_ofPred_eq] using h
  refine (lintegral_mono hBound).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator hF)]
  change (∫⁻ p, F.indicator 1 p ∂μ) + (∫⁻ _, ε ∂μ) = _
  rw [lintegral_indicator_one hF, lintegral_const, measure_univ, mul_one]

end
end BoseEinstein

import BoseEinstein.CanonicalWholePeriodEligibleDiameter

/-! Joint failure on a union of physical site regions from canonical eligible-count tails. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open MarkedSegment
open scoped ENNReal

noncomputable section

/-- Number conservation bounds the unmarked terminal deficiency by the
occupation deficiency and the escape events of the two physical halves. -/
theorem canonicalLoop_measure_longTerminal_lt_le (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (A : Set (Torus b.side))
    (Q k : ℕ) (m : ℝ) :
    canonicalLoopMeasure b v T {p | ((canonicalTerminalLongLabels b A Q p).card : ℝ) < m} ≤
      canonicalLoopMeasure b v T {p | canonicalLongCycleProbeCount b T D Q p ≤ m + k} +
      ∑ i : Bool, canonicalLoopMeasure b v T
        {p | k ≤ (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card} := by
  let μ := canonicalLoopMeasure b v T
  let E : Set (CanonicalLoopSample b) := {p | canonicalLongCycleProbeCount b T D Q p ≤ m + k}
  let G (i : Bool) : Set (CanonicalLoopSample b) :=
    {p | k ≤ (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card}
  calc
    _ ≤ μ (E ∪ ⋃ i, G i) := measure_mono_ae (by
      filter_upwards [canonicalLongCycleProbeCount_le_terminal_add_escape_ae b v T hD A Q] with p hp hLow
      by_cases hG : p ∈ ⋃ i, G i
      · exact Or.inr hG
      apply Or.inl
      have hN (i : Bool) : ((canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card : ℝ) < k := by
        have hi : p ∉ G i := fun hg ↦ hG (mem_iUnion.mpr ⟨i, hg⟩)
        exact_mod_cast (lt_of_not_ge hi : (canonicalProbeEscapingLabels b D A
          (canonicalLoopHalfPath b T i p)).card < k)
      have hLow' : ((canonicalTerminalLongLabels b A Q p).card : ℝ) < m := hLow
      change canonicalLongCycleProbeCount b T D Q p ≤ m + k
      linarith [hN false, hN true])
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl (by
      simpa only [tsum_fintype] using measure_iUnion_le (μ := μ) G))

/-- The shortage probability for eligible terminal segments that pass the
whole-period diameter cutoff, in terms of the physical long-label deficit
and the exact admissible large-diameter count coefficient. -/
theorem canonicalMarkedLoop_measure_shortDiameterEligible_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (Q k offset n : ℕ) (R : ℝ)
    (hPQ : halfPieces k ≤ Q) (α : Icc (0 : ℝ) 1)
    (hαP : 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2) {m u : ℝ} (hu : u + n ≤ m / 20) :
    canonicalMarkedLoopMeasure b v T α
      {p | ((canonicalTerminalShortDiameterEligibleLabels b T A Q k R p).card : ℝ) ≤ u} ≤
      (canonicalLoopMeasure b v T {p | (α : ℝ) * (canonicalTerminalLongLabels b A Q p).card < m} +
        ENNReal.ofReal (Real.exp (-m / 80))) +
      ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k) offset
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T := by
  let μ := canonicalMarkedLoopMeasure b v T α
  let E : Set (CanonicalMarkedLoopSample b) := {p | canonicalTerminalEligibleCount b A Q (halfPieces k) p ≤ m / 20}
  let G : Set (CanonicalMarkedLoopSample b) := {p | n ≤ (eligibleCenters p.1.1 (halfPieces k)
    (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2).card}
  calc
    _ ≤ μ (E ∪ G) := measure_mono (by
      intro p hp
      by_cases hG : p ∈ G
      · exact Or.inr hG
      apply Or.inl
      have hHigh : ((eligibleCenters p.1.1 (halfPieces k)
          (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2).card : ℝ) ≤ n := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hG))
      change canonicalTerminalEligibleCount b A Q (halfPieces k) p ≤ m / 20
      rw [canonicalTerminalEligibleCount_eq_short_add_large]
      exact (add_le_add hp hHigh).trans hu)
    _ ≤ μ E + μ G := measure_union_le _ _
    _ ≤ _ := add_le_add (canonicalMarkedLoop_measure_eligibleCount_lowerTail b v T hZ hA hPQ α hαP m)
      (canonicalMarkedLoop_measure_manyEligibleLargeDiameter_le b v T hA Q k offset R α n)

/-- Joint shortage at every tested site forces shortage on their physical
union. This deterministic implication also permits region overlaps. -/
theorem canonicalTerminalShortDiameterEligible_union_card_le {I : Type*} (b : Box) (T : Temperature)
    (S : Finset I) (A : I → Set (Torus b.side)) (Q k : ℕ) (R : ℝ)
    (p : CanonicalMarkedLoopSample b) :
    (canonicalTerminalShortDiameterEligibleLabels b T (⋃ i ∈ S, A i) Q k R p).card ≤
      ∑ i ∈ S, (canonicalTerminalShortDiameterEligibleLabels b T (A i) Q k R p).card := by
  refine (Finset.card_le_card (t := S.biUnion (fun i ↦ canonicalTerminalShortDiameterEligibleLabels
    b T (A i) Q k R p)) ?_).trans Finset.card_biUnion_le
  intro x hx
  simp only [canonicalTerminalShortDiameterEligibleLabels, Finset.mem_filter, mem_eligibleCenters,
    canonicalTerminalLongLabels, Finset.mem_univ, true_and, mem_iUnion] at hx
  obtain ⟨⟨⟨⟨i, hi, hA⟩, hQ⟩, hEligible⟩, hDiameter⟩ := hx
  exact Finset.mem_biUnion.mpr ⟨i, hi, by
    simpa only [canonicalTerminalShortDiameterEligibleLabels, Finset.mem_filter, mem_eligibleCenters,
      canonicalTerminalLongLabels, Finset.mem_univ, true_and] using
      And.intro (And.intro (And.intro hA hQ) hEligible) hDiameter⟩

/-- The canonical estimate for simultaneous shortage at a finite family
of physical sites. It uses one aggregate long-cycle population and one
admissible diameter-loss coefficient on their union. -/
theorem canonicalMarkedLoop_measure_jointShortDiameterEligible_le {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (S : Finset I) (A : I → Set (Torus b.side)) (hA : ∀ i ∈ S, MeasurableSet (A i))
    (Q k offset n : ℕ) (R : ℝ) (hPQ : halfPieces k ≤ Q) (α : Icc (0 : ℝ) 1)
    (hαP : 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2) (m : ℝ) (u : I → ℝ)
    (hu : (∑ i ∈ S, u i) + n ≤ m / 20) :
    canonicalMarkedLoopMeasure b v T α {p | ∀ i ∈ S,
      ((canonicalTerminalShortDiameterEligibleLabels b T (A i) Q k R p).card : ℝ) ≤ u i} ≤
      (canonicalLoopMeasure b v T {p | (α : ℝ) *
        (canonicalTerminalLongLabels b (⋃ i ∈ S, A i) Q p).card < m} +
        ENNReal.ofReal (Real.exp (-m / 80))) +
      ∫⁻ p, ∑ B ∈ admissibleCollections p.1 (halfPieces k) offset
        (canonicalTerminalLargeDiameterLabels b T (⋃ i ∈ S, A i) Q k R p) n,
        ∏ _i ∈ B, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T := by
  let U := ⋃ i ∈ S, A i
  have hU : MeasurableSet U := S.measurableSet_biUnion hA
  refine (measure_mono (t := {p | ((canonicalTerminalShortDiameterEligibleLabels b T U Q k R p).card : ℝ) ≤
    ∑ i ∈ S, u i}) ?_).trans
    (canonicalMarkedLoop_measure_shortDiameterEligible_le b v T hZ hU Q k offset n R hPQ α hαP hu)
  intro p hp
  have hCard := canonicalTerminalShortDiameterEligible_union_card_le b T S A Q k R p
  have hCard' : ((canonicalTerminalShortDiameterEligibleLabels b T U Q k R p).card : ℝ) ≤
      ∑ i ∈ S, ((canonicalTerminalShortDiameterEligibleLabels b T (A i) Q k R p).card : ℝ) := by
    exact_mod_cast hCard
  exact hCard'.trans (Finset.sum_le_sum hp)

end
end BoseEinstein

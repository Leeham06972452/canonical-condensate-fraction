import BoseEinstein.CanonicalLongProbeLowerTail
import BoseEinstein.CanonicalWholePeriodDisjointCoefficient

/-! Joint physical mark shortage reduced to three canonical analytic estimates. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set MarkedSegment
open scoped ENNReal

noncomputable section

/-- Simultaneous shortage of short-diameter eligible marks on physical
sites. The pressure and short-cycle moment concern the same normalized
closed canonical paths used to form the tested marks. `escape` bounds the
two physical half-leg counts and `diameter` bounds the inclusive string
coefficient with all anchors distinct. -/
theorem canonicalMarkedLoop_measure_jointGoodSiteMarkTail {I : Type*}
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (J : Finset I) (A : I → Set (Torus b.side)) (hA : ∀ i ∈ J, MeasurableSet (A i))
    {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (Q k escapeCount diameterCount : ℕ) (R : ℝ) (hPQ : halfPieces k ≤ Q)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (hαP : 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2)
    {field fieldShort thermal margin scale m : ℝ} (hfield : 0 ≤ field) (hfieldShort : 0 ≤ fieldShort)
    (hPressure : canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * scale)))
    (hShort : mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) fieldShort ≤
      Real.exp (fieldShort * ((thermal + margin / 8) * scale)))
    (hReserve : m / (α : ℝ) + escapeCount ≤ (margin / 4) * scale)
    (u : I → ℝ) (hu : (∑ i ∈ J, u i) + diameterCount ≤ m / 20)
    (escape : Bool → ℝ≥0∞)
    (hEscape : ∀ i : Bool, canonicalLoopMeasure b v T
      {p | escapeCount ≤ (canonicalProbeEscapingLabels b D (⋃ j ∈ J, A j) (canonicalLoopHalfPath b T i p)).card} ≤ escape i)
    (diameter : ℝ≥0∞)
    (hDiameter : (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
      (canonicalTerminalLargeDiameterLabels b T (⋃ j ∈ J, A j) Q k R p) diameterCount,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤ diameter) :
    canonicalMarkedLoopMeasure b v T α {p | ∀ j ∈ J,
      ((canonicalTerminalShortDiameterEligibleLabels b T (A j) Q k R p).card : ℝ) ≤ u j} ≤
      ENNReal.ofReal (Real.exp (-field * (margin * scale / 2)) +
        Real.exp (-fieldShort * (margin * scale / 8))) +
      (∑ i : Bool, escape i) + ENNReal.ofReal (Real.exp (-m / 80)) + diameter := by
  let μ := canonicalLoopMeasure b v T
  let ν := canonicalMarkedLoopMeasure b v T α
  let U := ⋃ j ∈ J, A j
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let P := halfPieces k
  have hU : MeasurableSet U := J.measurableSet_biUnion hA
  let C := canonicalTerminalLongLabels b U Q
  let E : Set (CanonicalMarkedLoopSample b) := {p | canonicalTerminalEligibleCount b U Q P p ≤ m / 20}
  let G : Set (CanonicalMarkedLoopSample b) := {p | diameterCount ≤ (eligibleCenters p.1.1 P
    (canonicalTerminalLargeDiameterLabels b T U Q k R p.1) p.2).card}
  let shortAt (V : Set (Torus b.side)) (p : CanonicalMarkedLoopSample b) :=
    ((canonicalTerminalShortDiameterEligibleLabels b T V Q k R p).card : ℝ)
  let L : Set (CanonicalLoopSample b) := {p | (α : ℝ) * (C p).card < m}
  let N : Set (CanonicalLoopSample b) := {p | canonicalLongCycleProbeCount b T D Q p ≤ (margin / 4) * scale}
  let ε := Real.exp (-field * (margin * scale / 2)) + Real.exp (-fieldShort * (margin * scale / 8))
  have hN : μ N ≤ ENNReal.ofReal ε := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ N) (by dsimp only [ε]; positivity)]
    exact canonicalLoop_real_longCycleProbeCount_lowerTail_of_pressure b v T hZ hD Q
      hfield hfieldShort hPressure hShort
  have hL : μ L ≤ ENNReal.ofReal ε + ∑ i : Bool, escape i := by
    have hScale : L = {p | ((C p).card : ℝ) < m / (α : ℝ)} := by
      ext p
      change (α : ℝ) * (C p).card < m ↔ ((C p).card : ℝ) < m / (α : ℝ)
      rw [lt_div_iff₀ hα, mul_comm]
    rw [hScale]
    refine (canonicalLoop_measure_longTerminal_lt_le b v T hD U Q escapeCount (m / (α : ℝ))).trans
      (add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ hEscape i))
    exact (measure_mono (fun _ hp ↦ le_trans hp hReserve)).trans hN
  have hE : ν E ≤ (ENNReal.ofReal ε + ∑ i : Bool, escape i) + ENNReal.ofReal (Real.exp (-m / 80)) :=
    (canonicalMarkedLoop_measure_eligibleCount_lowerTail b v T hZ hU hPQ α hαP m).trans
      (add_le_add hL le_rfl)
  have hG : ν G ≤ diameter := (canonicalMarkedLoop_measure_manyEligibleLargeDiameter_le_inclusive
    b v T hU Q k R α diameterCount).trans hDiameter
  calc
    _ ≤ ν (E ∪ G) := measure_mono (by
      intro p hp
      by_cases h : p ∈ G
      · exact Or.inr h
      apply Or.inl
      have hLow : shortAt U p ≤ ∑ j ∈ J, u j := by
        have hCard := canonicalTerminalShortDiameterEligible_union_card_le b T J A Q k R p
        have hCard' : shortAt U p ≤ ∑ j ∈ J, shortAt (A j) p := by
          dsimp only [shortAt, U]
          exact_mod_cast hCard
        exact hCard'.trans (Finset.sum_le_sum hp)
      have hHigh : ((eligibleCenters p.1.1 P
          (canonicalTerminalLargeDiameterLabels b T U Q k R p.1) p.2).card : ℝ) ≤ diameterCount := by
        exact_mod_cast (le_of_lt (lt_of_not_ge h))
      change canonicalTerminalEligibleCount b U Q (halfPieces k) p ≤ m / 20
      rw [canonicalTerminalEligibleCount_eq_short_add_large]
      exact (add_le_add hLow hHigh).trans hu)
    _ ≤ ν E + ν G := measure_union_le _ _
    _ ≤ _ := add_le_add hE hG

end
end BoseEinstein

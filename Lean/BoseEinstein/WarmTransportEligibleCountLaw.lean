import BoseEinstein.WarmTransportObservedTerminalCount
import BoseEinstein.WarmTransportCandidateLongUpper

/-! # The observed eligible count has its original canonical law -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere MarkedSegment
open scoped Classical ENNReal

noncomputable section

open private Eligible.lt_rootedCycleLength from BoseEinstein.WarmTransportCandidateLongUpper

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)

local notation "P" => Equiv.Perm (Fin b.particles)
local notation "I" => Fin b.particles
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "twoCut" => fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2)

set_option maxHeartbeats 1400000 in
/-- The selected test of the exposed eligible count can be pulled back to
the actual fixed two-cut law without losing any labels or positions. -/
theorem lintegral_fullyLiftedFreezeMeasure_eligibleCount_eq_twoCut
    (a c : P) (mark : I → Bool) (U : Set (Torus b.side)) (hU : MeasurableSet U)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    let s := stitch a c mark
    (∫⁻ p, Φ (s.warmTransportEligibleTerminalCount U p.1) ∂s.fullyLiftedFreezeMeasure v) =
      ∫⁻ p, Φ (ENNReal.ofReal (canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k)
        ((a.symm * c, loopSampleRelabelSecondCut b a p), mark ∘ a))) ∂twoCut a c := by
  intro s
  let count (E : LabelledEndpoints b × WholePeriodPathArray b) :=
    ∑ i : s.Active, U.indicator (1 : Torus b.side → ℝ≥0∞) (E.1.2 (a i.val))
  have hCount : Measurable count := Finset.measurable_fun_sum _ (fun i _ ↦
    (measurable_const.indicator hU).comp ((measurable_pi_apply (a i.val)).comp measurable_fst.snd))
  have hRead (p : s.LiftedFreezeSample) (i : s.Active) :
      s.physicalFreezeEnds p.1 i 0 = (s.reconstructPhysicalFreeze p).1.2 (a i.val) := by
    rw [← s.physicalFreezeMark_vertex p i 0, s.physicalFreezeVertex_eq_reconstruct, s.physicalFreezeMark_index]
    exact relabelConfiguration_apply b a _ i.val
  have hLift (p : s.LiftedFreezeSample) : s.warmTransportEligibleTerminalCount U p.1 =
      count (s.reconstructPhysicalFreeze p) := by
    unfold OpenArmWholePeriodStitch.warmTransportEligibleTerminalCount count
    simp_rw [hRead p]
  have hRaw (p : LoopPathSample b) :
      count (fixedTwoCutChronologicalPaths b s.halfTime a c p) =
        ENNReal.ofReal (canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k)
          ((a.symm * c, loopSampleRelabelSecondCut b a p), mark ∘ a)) := by
    let q : CanonicalLoopSample b := (a.symm * c, loopSampleRelabelSecondCut b a p)
    have hE (i : I) : canonicalPhaseZeroPosition b i q = p.1.2 (a i) :=
      relabelConfiguration_apply b a _ i
    let term (i : I) := if Eligible (a.symm * c) (halfPieces k) (mark ∘ a) i ∧ p.1.2 (a i) ∈ U
      then (1 : ℝ) else 0
    have hTerm (i : I) : 0 ≤ term i := ite_nonneg zero_le_one le_rfl
    have hSum : canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k) (q, mark ∘ a) =
        ∑ i, term i := by
      unfold canonicalTerminalEligibleCount canonicalTerminalLongLabels
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : Eligible (a.symm * c) (halfPieces k) (mark ∘ a) i
      · simp [q, hE i, hi, Eligible.lt_rootedCycleLength hi, term, Set.indicator]
      · simp [q, hE i, hi, term, Set.indicator]
    change (∑ i : s.Active, U.indicator 1 (p.1.2 (a i.val))) = _
    rw [hSum, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hTerm i)]
    calc
      _ = ∑ i ∈ s.active, U.indicator (1 : Torus b.side → ℝ≥0∞) (p.1.2 (a i)) :=
        Finset.sum_coe_sort s.active _
      _ = _ := by
        change (∑ i ∈ Finset.univ.filter (Eligible (a.symm * c) (halfPieces k) (mark ∘ a)),
          U.indicator 1 (p.1.2 (a i))) = _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : Eligible (a.symm * c) (halfPieces k) (mark ∘ a) i <;>
          by_cases hx : p.1.2 (a i) ∈ U <;> simp [hi, hx, term, Set.indicator]
  simp_rw [hLift, ← hRaw]
  have hScore : Measurable (fun p ↦ Φ (count p)) := hΦ.comp hCount
  rw [← lintegral_map hScore s.measurable_reconstructPhysicalFreeze,
    ← lintegral_map hScore (measurable_fixedTwoCutChronologicalPaths b s.halfTime a c)]
  exact congrArg (fun μ ↦ ∫⁻ p, Φ (count p) ∂μ) (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v).symm

end
end BoseEinstein

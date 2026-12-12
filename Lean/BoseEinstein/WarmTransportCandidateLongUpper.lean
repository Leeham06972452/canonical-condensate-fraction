import BoseEinstein.WarmTransportCanonicalCandidateMean

/-! The candidate count is bounded by the long-cycle phase-zero population. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCanonicalStitchCandidateMass from BoseEinstein.WarmTransportTerminalMassSelectionPenalty
open private sum_wholePeriodCanonicalMarkWeight_marked from BoseEinstein.WarmTransportCandidateMassUpper
open private measurableSet_canonicalTerminalLongLabel from BoseEinstein.CanonicalTerminalLongMarkMass

noncomputable section

private theorem pow_rootedCycleLength_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (σ ^ rootedCycleLength σ i) i = i := by
  by_cases h : σ i = i
  · simp [rootedCycleLength, rootedCycleWord, h]
  · have hc := Equiv.Perm.isCycle_cycleOf σ h
    rw [show rootedCycleLength σ i = orderOf (Equiv.Perm.cycleOf σ i) by
      simp only [rootedCycleLength, rootedCycleWord, ite_eq_right h, Equiv.Perm.length_toList, hc.orderOf]]
    rw [← Equiv.Perm.cycleOf_pow_apply_self, pow_orderOf_eq_one]
    rfl

private theorem Eligible.lt_rootedCycleLength {N periods : ℕ} {σ : Equiv.Perm (Fin N)}
    {m : Fin N → Bool} {i : Fin N} (h : Eligible σ periods m i) :
    periods < rootedCycleLength σ i := by
  by_contra! hLength
  have hConflict := (h.2 _ (rootedCycleLength_pos σ i) hLength).1
  rw [pow_rootedCycleLength_apply, h.1] at hConflict
  contradiction

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "I" => Fin b.particles
local notation "M" => I → Bool
local notation "twoCut" => fixedTwoCutLoopMeasure b v (T.val⁻¹ / 2)
local notation "stitch" => wholePeriodCanonicalStitch b T k
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "candidate" => warmTransportCanonicalStitchCandidateMass b T k v r reg clearance cap visitors
local notation "mark" => wholePeriodCanonicalMarkWeight b

set_option maxHeartbeats 1500000 in
private theorem warmTransportCanonicalStitchCandidateMass_le_markedLongPhaseZero (a c : P) (m : M)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    candidate home U a c m ≤ ∑ i : I, if m (a i) ∧ halfPieces k < rootedCycleLength (a.symm * c) i then
      twoCut a c {p | p.1.2 (a i) ∈ U} else 0 := by
  let s := stitch a c m
  unfold warmTransportCanonicalStitchCandidateMass
  change (if h : Nonempty s.Active then _ else 0) ≤ _
  by_cases h : Nonempty s.Active
  · rw [dite_eq_left h]
    let fill := s.canonicalFreezeFill (Classical.choice h)
    rw [s.sum_warmTransportClosedCandidateTerminalMass_eq_lifted v r reg clearance cap visitors fill home U hHome hU]
    refine Finset.sum_le_sum_of_injOn (fun i : s.Active ↦ i.val) Subtype.val_injective.injOn
      (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ _ ↦ bot_le)
    intro i _
    have hEligible : Eligible (a.symm * c) (halfPieces k) (m ∘ a) i.val := s.eligible i.val i.property
    rw [ite_eq_left ⟨hEligible.1, Eligible.lt_rootedCycleLength hEligible⟩]
    calc
      _ ≤ s.fullyLiftedFreezeMeasure v {p | s.physicalFreezeEnds p.1 i 0 ∈ U} := measure_mono fun _ hp ↦ hp.1.1
      _ = _ := s.fullyLiftedFreezeMeasure_phaseZero_mem_eq_twoCut v i U hU
  · rw [dite_eq_right h]
    exact bot_le

set_option maxHeartbeats 2000000 in
/-- Eligibility forces the phase-zero label to belong to a cycle longer
than the actual odd removal window. The exact candidate upper bound only
counts that canonical long-cycle population. -/
theorem wholePeriodCanonicalCandidateTerminalMass_le_longCount
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U ≤
      ∑ i : I, canonicalLoopMeasure b v T {p | i ∈ canonicalTerminalLongLabels b U (halfPieces k) p} := by
  let L (a c : P) (i : I) := if halfPieces k < rootedCycleLength (a.symm * c) i then
    twoCut a c {p | p.1.2 (a i) ∈ U} else 0
  have hBound (a c : P) : (∑ m : M, mark α m * candidate home U a c m) ≤ ∑ i : I, L a c i := by
    calc
      _ ≤ ∑ m : M, mark α m * ∑ i : I, if m (a i) then L a c i else 0 := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl ?_
        refine (warmTransportCanonicalStitchCandidateMass_le_markedLongPhaseZero b T k v r reg clearance
          cap visitors a c m home U hHome hU).trans_eq ?_
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : m (a i) <;> simp [L, h]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        have hFactor (m : M) : mark α m * (if m (a i) then L a c i else 0) =
            (if m (a i) then mark α m else 0) * L a c i := by cases m (a i) <;> simp
        simp_rw [hFactor]
        rw [← Finset.sum_mul, sum_wholePeriodCanonicalMarkWeight_marked b hα hα₁, one_mul]
  unfold wholePeriodCanonicalCandidateTerminalMass
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hBound a c)).trans_eq ?_
  have hApply (i : I) : canonicalLoopMeasure b v T {p | i ∈ canonicalTerminalLongLabels b U (halfPieces k) p} =
      norm * ∑ a : P, ∑ c : P, L a c i := by
    have hMeas := measurableSet_canonicalTerminalLongLabel b hU (halfPieces k) i
    have hFac : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = (b.particles.factorial : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast]
    rw [canonicalLoopMeasure_eq_twoCutSum, wholePeriodCanonicalNormalization]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, mul_assoc, hFac]
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [Measure.map_apply (measurable_const.prodMk (loopSampleRelabelSecondCut b a).measurable) hMeas]
    have hSet : (fun p : LoopPathSample b ↦ (a.symm * c, loopSampleRelabelSecondCut b a p)) ⁻¹'
        {p | i ∈ canonicalTerminalLongLabels b U (halfPieces k) p} =
          {p | p.1.2 (a i) ∈ U ∧ halfPieces k < rootedCycleLength (a.symm * c) i} := by
      ext p
      simp only [mem_preimage, mem_ofPred_eq, canonicalTerminalLongLabels, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [show canonicalPhaseZeroPosition b i (a.symm * c, loopSampleRelabelSecondCut b a p) =
        p.1.2 (a i) from relabelConfiguration_apply b a p.1.2 i]
    rw [hSet]
    by_cases h : halfPieces k < rootedCycleLength (a.symm * c) i <;> simp [L, h]
  simp_rw [hApply, ← Finset.mul_sum]
  congr 1
  calc
    (∑ a : P, ∑ c : P, ∑ i : I, L a c i) = ∑ a : P, ∑ i : I, ∑ c : P, L a c i :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 1500000 in
/-- The terminal candidate intensity is at most the reference long-cycle
density plus the canonical mean absolute population deviation. -/
theorem wholePeriodCanonicalCandidateTerminalMass_div_volume_le
    (hZ : 0 < interactionPartitionFunction b v T)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (hV : 0 < (volume : Measure X).real U)
    (target : ℝ) :
    (wholePeriodCanonicalCandidateTerminalMass b T k v r reg clearance cap visitors α home U).toReal /
        (volume : Measure X).real U ≤
      target + canonicalTerminalLongCountDeviation b v T U (halfPieces k) target := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let Ω := CanonicalLoopSample b
  let V := (volume : Measure X).real U
  let C (i : I) : Set Ω := {p | i ∈ canonicalTerminalLongLabels b U (halfPieces k) p}
  let counts (p : Ω) : ℝ := (canonicalTerminalLongLabels b U (halfPieces k) p).card
  have hMeas (i : I) : MeasurableSet (C i) := measurableSet_canonicalTerminalLongLabel b hU (halfPieces k) i
  have hSummands (i : I) : Integrable ((C i).indicator 1) μ :=
    (integrable_const (1 : ℝ)).indicator (hMeas i)
  have hCount (p : Ω) : counts p = ∑ i : I, (C i).indicator 1 p := by
    unfold counts canonicalTerminalLongLabels
    rw [← Finset.sum_boole (R := ℝ)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Set.indicator, C, mem_ofPred_eq, Pi.one_apply, canonicalTerminalLongLabels,
        Finset.mem_filter, Finset.mem_univ, true_and]
  have hInt : Integrable (fun p ↦ counts p / V) μ := (canonicalTerminalLongLabels_integrable b hU (halfPieces k) μ).div_const V
  have hIntegrated : (∫ p, counts p ∂μ) = ∑ i : I, μ.real (C i) := by
    simp_rw [hCount]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hSummands i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hMeas i)
  have hBound := wholePeriodCanonicalCandidateTerminalMass_le_longCount
    b T k v r reg clearance cap visitors hα hα₁ home U hHome hU
  have hFin : (∑ i : I, μ (C i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
  have hReal := ENNReal.toReal_mono hFin hBound
  rw [ENNReal.toReal_sum (fun (_ : I) _ ↦ measure_ne_top μ _)] at hReal
  calc
    _ ≤ (∑ i : I, μ.real (C i)) / V := div_le_div_of_nonneg_right hReal hV.le
    _ = ∫ p, counts p / V ∂μ := by rw [← hIntegrated, integral_div]
    _ ≤ ∫ p, target + |counts p / V - target| ∂μ := by
      refine integral_mono hInt ((integrable_const target).add (hInt.sub (integrable_const target)).abs)
        (fun p ↦ ?_)
      linarith only [le_abs_self (counts p / V - target)]
    _ = _ := by
      have hAbs : Integrable (fun p ↦ |counts p / V - target|) μ :=
        (hInt.sub (integrable_const target)).abs
      rw [integral_add (integrable_const target) hAbs, integral_const, probReal_univ, one_smul]
      rfl

end
end BoseEinstein

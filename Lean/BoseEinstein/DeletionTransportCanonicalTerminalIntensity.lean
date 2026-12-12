import BoseEinstein.DeletionTransportTerminalIntensityPipeline

/-! # Canonical marked terminal supply and diameter losses in the calibrated intensity -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped ENNReal Classical
open private measurableSet_canonicalTerminalLongLabel measurable_canonicalTerminalEligibleCount
  from BoseEinstein.CanonicalTerminalLongMarkMass
open private integrable_terminalCountDensity
  from BoseEinstein.DeletionTransportTerminalIntensityPipeline

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)
variable {A : Set (Torus b.side)}

/-- The observed eligible phase-zero terminal labels of the marked closed sample. -/
def canonicalTerminalEligibleLabels (Q periods : ℕ) (p : CanonicalMarkedLoopSample b) :
    Finset (Fin b.particles) :=
  eligibleCenters p.1.1 periods (canonicalTerminalLongLabels b A Q p.1) p.2

private theorem measurable_finset_card_of_mem {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] (s : Ω → Finset I)
    (hs : ∀ i, MeasurableSet {ω | i ∈ s ω}) : Measurable (fun ω ↦ (s ω).card) := by
  have heq (ω : Ω) : (s ω).card = ∑ i, if i ∈ s ω then (1 : ℕ) else 0 := by
    have hfilter : s ω = Finset.univ.filter (fun i ↦ i ∈ s ω) := by ext i; simp
    conv_lhs => rw [hfilter, Finset.card_filter]
  simp_rw [heq]
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.ite (hs i) measurable_const

private theorem measurableSet_canonicalTerminalEligibleLabel (hA : MeasurableSet A) (Q periods : ℕ)
    (i : Fin b.particles) :
    MeasurableSet {p | i ∈ canonicalTerminalEligibleLabels b (A := A) Q periods p} := by
  simp only [canonicalTerminalEligibleLabels, mem_eligibleCenters, ofPred_and]
  exact (measurable_fst (measurableSet_canonicalTerminalLongLabel b hA Q i)).inter
    ((measurable_fst.fst.prodMk measurable_snd)
      (MeasurableSet.of_discrete (s := {q : Equiv.Perm (Fin b.particles) × (Fin b.particles → Bool) |
        Eligible q.1 periods q.2 i})))

private theorem canonicalTerminalShortDiameterEligibleLabels_subset (Q k : ℕ) (R : ℝ)
    (p : CanonicalMarkedLoopSample b) :
    canonicalTerminalShortDiameterEligibleLabels b T A Q k R p ⊆
      canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p :=
  Finset.filter_subset _ _

private theorem measurable_canonicalTerminalEligibleDiameterDiff (hA : MeasurableSet A)
    (Q k : ℕ) (R : ℝ) :
    Measurable (fun p ↦ (canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p \
      canonicalTerminalShortDiameterEligibleLabels b T A Q k R p).card) := by
  apply measurable_finset_card_of_mem
  intro i
  have heq : {p | i ∈ canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p \
      canonicalTerminalShortDiameterEligibleLabels b T A Q k R p} =
      {p | i ∈ canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p} ∩
        {p | canonicalWholePeriodDiameterFail b T k R i p.1} := by
    ext p
    simp only [canonicalTerminalShortDiameterEligibleLabels, mem_inter_iff, Finset.mem_sdiff,
      mem_ofPred_eq, Finset.mem_filter, canonicalTerminalEligibleLabels]
    tauto
  rw [heq]
  exact (measurableSet_canonicalTerminalEligibleLabel b hA Q (halfPieces k) i).inter
    (measurable_fst (measurableSet_canonicalWholePeriodDiameterFail b T k R i))

/-- The expected loss from the actual whole-period diameter test, after
eligibility and marking, is bounded by the unmarked diameter count per
unit volume. The independent mark probability cancels exactly. -/
theorem integral_canonicalTerminalEligibleDiameterLoss_le_unmarked
    (hZ : 0 < interactionPartitionFunction b v T) (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A) (Q k : ℕ) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) :
    let V := (volume : Measure (Torus b.side)).real A
    (∫ p, ((canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p \
      canonicalTerminalShortDiameterEligibleLabels b T A Q k R p).card : ℝ) / ((α : ℝ) * V)
      ∂canonicalMarkedLoopMeasure b v T α) ≤
      ∫ p, ((canonicalTerminalLargeDiameterLabels b T A Q k R p).card : ℝ) / V
        ∂canonicalLoopMeasure b v T := by
  intro V
  let μ := canonicalLoopMeasure b v T
  let η := markLaw (ι := Fin b.particles) α
  let ν := μ.prod η
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod η))
  let large := canonicalTerminalLargeDiameterLabels b T A Q k R
  let E (p : CanonicalMarkedLoopSample b) := canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) p \
    canonicalTerminalShortDiameterEligibleLabels b T A Q k R p
  let M (p : CanonicalMarkedLoopSample b) := (large p.1).filter (fun i ↦ p.2 i = true)
  have hM (p : CanonicalMarkedLoopSample b) : ((M p).card : ℝ) = terminalMarkedCount (large p.1) p.2 := by
    dsimp only [M]
    rw [Finset.card_filter, Nat.cast_sum, terminalMarkedCount]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.2 i = true <;> simp [terminalMarkIndicator, hi]
  have hMMeas : Measurable (fun p ↦ (M p).card) := by
    apply measurable_finset_card_of_mem
    intro i
    simp only [M, large, canonicalTerminalLargeDiameterLabels, Finset.mem_filter, ofPred_and]
    exact ((measurable_fst (measurableSet_canonicalTerminalLongLabel b hA Q i)).inter
      (measurable_fst (measurableSet_canonicalWholePeriodDiameterFail b T k R i))).inter
      (measurable_snd (MeasurableSet.of_discrete (s := {m : Fin b.particles → Bool | m i = true})))
  have hIntM : Integrable (fun p : CanonicalMarkedLoopSample b ↦ terminalMarkedCount (large p.1) p.2) ν := by
    simpa only [div_one, hM] using integrable_terminalCountDensity ν M hMMeas zero_lt_one
  have hSub (p : CanonicalMarkedLoopSample b) : E p ⊆ M p := by
    intro i hi
    obtain ⟨hE, hN⟩ := Finset.mem_sdiff.mp hi
    have hFail : canonicalWholePeriodDiameterFail b T k R i p.1 := by
      by_contra h
      exact hN (Finset.mem_filter.mpr ⟨hE, h⟩)
    obtain ⟨hLong, hEligible⟩ := mem_eligibleCenters.mp hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLong, hFail⟩, hEligible.1⟩
  have hD : 0 < (α : ℝ) * V := mul_pos hα hVol
  have hIntE := integrable_terminalCountDensity ν E
    (measurable_canonicalTerminalEligibleDiameterDiff b T hA Q k R) hD
  calc
    _ ≤ ∫ p : CanonicalMarkedLoopSample b, terminalMarkedCount (large p.1) p.2 / ((α : ℝ) * V) ∂ν := by
      apply integral_mono hIntE (hIntM.div_const _)
      intro p
      change ((E p).card : ℝ) / ((α : ℝ) * V) ≤ terminalMarkedCount (large p.1) p.2 / _
      rw [← hM p]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hSub p))) hD.le
    _ = _ := integral_terminalMarkedDiameterCount_eq α hα large hVol hIntM

variable {Ω : Type*} [ambient : MeasurableSpace Ω]
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- The measured marked-path count calibrates the unary intensity on a
physical extension of the canonical marked law. A local frozen-neighborhood
test and the positive-selection record witness which short eligible paths
enter the retained count. -/
theorem canonicalTerminalEndpointIntensity_error_of_eligibleSupply
    {m : MeasurableSpace Ω} (hm : m ≤ ambient)
    (hZ : 0 < interactionPartitionFunction b v T) (hA : MeasurableSet A)
    (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (Q k : ℕ) (R : ℝ) (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ))
    (read : Ω → CanonicalMarkedLoopSample b)
    (hRead : @MeasurePreserving Ω _ ambient _ read ν (canonicalMarkedLoopMeasure b v T α))
    (retained recorded labels : Ω → Finset (Fin b.particles))
    (bad : Set Ω) (hBad : @MeasurableSet Ω ambient bad)
    (f : Ω → Fin b.particles → Torus b.side → ℝ) (q : Fin b.particles → Ω → ℝ)
    {e supplyError diameterError selection ε : ℝ} {n : ℕ}
    (hSelection₀ : 0 ≤ selection) (hε : 0 ≤ ε)
    (hRetained : @Measurable Ω ℕ ambient _ (fun ω ↦ (retained ω).card))
    (hSupply : (∫ p, |canonicalTerminalEligibleCount b A Q (halfPieces k) p /
      ((α : ℝ) * (volume : Measure (Torus b.side)).real A) - e|
        ∂canonicalMarkedLoopMeasure b v T α) ≤ supplyError)
    (hLarge : (∫ p, ((canonicalTerminalLargeDiameterLabels b T A Q k R p).card : ℝ) /
      (volume : Measure (Torus b.side)).real A ∂canonicalLoopMeasure b v T) ≤ diameterError) :
    let D := (α : ℝ) * (volume : Measure (Torus b.side)).real A
    let eligible := canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) ∘ read
    let short := canonicalTerminalShortDiameterEligibleLabels b T A Q k R ∘ read
    let p i ω := if i ∈ labels ω then ∫ x in A, f ω i x else 0
    @Measurable Ω ℕ ambient _ (fun ω ↦ (short ω ∩ recorded ω).card) →
    (∀ᵐ ω ∂ν, retained ω ⊆ eligible ω ∧ (ω ∉ bad → short ω \ recorded ω ⊆ retained ω)) →
    (∫ ω, ((short ω ∩ recorded ω).card : ℝ) / D ∂ν) ≤
      selection * (∫ ω, ((eligible ω).card : ℝ) / D ∂ν) →
    (∀ i, Integrable (p i) ν) →
    (∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ ∀ i, |q i ω - p i ω| ≤ if i ∈ labels ω then ε else 0) →
    ν[(fun ω ↦ ((retained ω).card : ℝ) / D) | m] =ᵐ[ν] (fun ω ↦ (∑ i, q i ω) / D) →
    (∫ ω, |deletionEndpointIntensity (μ := volume) (labels ω) A (α : ℝ) (f ω) - e| ∂ν) ≤
      2 * supplyError + diameterError + e * ν.real bad + selection * (e + supplyError) +
        (n : ℝ) * ε / D := by
  intro D eligible short p hRecorded hSets hSelection hp hCaps hConditional
  let : MeasurableSpace Ω := ambient
  have hECard := measurable_finset_card_of_mem (canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k))
    (measurableSet_canonicalTerminalEligibleLabel b hA Q (halfPieces k))
  have hDCard := measurable_canonicalTerminalEligibleDiameterDiff b T hA Q k R
  have hSupplyMeas : Measurable (fun x ↦ |canonicalTerminalEligibleCount b A Q (halfPieces k) x / D - e|) :=
    (((measurable_canonicalTerminalEligibleCount b hA Q (halfPieces k)).div_const D).sub_const e).abs
  have hSupply' : (∫ ω, |((eligible ω).card : ℝ) / D - e| ∂ν) ≤ supplyError := by
    change (∫ ω, |((canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) (read ω)).card : ℝ) /
      D - e| ∂ν) ≤ supplyError
    simp_rw [show ∀ x, ((canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) x).card : ℝ) =
      canonicalTerminalEligibleCount b A Q (halfPieces k) x from
      fun x ↦ (canonicalTerminalEligibleCount_eq_card b A Q (halfPieces k) x).symm]
    have hMap := integral_map (μ := ν) hRead.measurable.aemeasurable hSupplyMeas.aestronglyMeasurable
    rw [hRead.map_eq] at hMap
    exact hMap.symm.le.trans hSupply
  have hLargeMeas : Measurable (fun x ↦ ((canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) x \
      canonicalTerminalShortDiameterEligibleLabels b T A Q k R x).card : ℝ) / D) :=
    ((measurable_of_countable (fun j : ℕ ↦ (j : ℝ))).comp hDCard).div_const D
  have hLarge' : (∫ ω, ((eligible ω \ short ω).card : ℝ) / D ∂ν) ≤ diameterError := by
    change (∫ ω, ((canonicalTerminalEligibleLabels b (A := A) Q (halfPieces k) (read ω) \
      canonicalTerminalShortDiameterEligibleLabels b T A Q k R (read ω)).card : ℝ) / D ∂ν) ≤ diameterError
    have hMap := integral_map (μ := ν) hRead.measurable.aemeasurable hLargeMeas.aestronglyMeasurable
    rw [hRead.map_eq] at hMap
    exact hMap.symm.le.trans
      ((integral_canonicalTerminalEligibleDiameterLoss_le_unmarked b v T hZ hA hVol Q k R α hα).trans hLarge)
  apply terminalEndpointIntensity_error_of_measured_losses ν hm eligible short retained recorded labels bad
    hBad A f q hα hVol hSelection₀ hε (hECard.comp hRead.measurable) hRetained
    (hDCard.comp hRead.measurable) hRecorded _ hSupply' hLarge' hSelection hp hCaps hConditional
  filter_upwards [hSets] with ω hω
  exact ⟨canonicalTerminalShortDiameterEligibleLabels_subset b T Q k R (read ω), hω⟩

end
end BoseEinstein

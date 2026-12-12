import BoseEinstein.WarmTransportObservedMoment

/-! # The observed terminal deviation pays only the mean mass lost to selection -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere MarkedSegment
open scoped Classical ENNReal

noncomputable section

open private measurable_canonicalTerminalEligibleCount from BoseEinstein.CanonicalTerminalLongMarkMass

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "closed" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors
local notation "readCount" => warmTransportEnvironmentObservedTerminalCount b T k r
local notation "deletion" => wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors

set_option maxHeartbeats 1600000 in
/-- On the actual normalized closed environment, absolute deviation of
the observed terminal count increases by at most its mean loss from the
original eligible population. The lost mean is accounted for by the exact
retained terminal deletion mass. -/
theorem lintegral_warmTransportObservedTerminalDeviation_add_retained_le
    (hZ : 0 < interactionPartitionFunction b v T)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) {home U : Set X} (hHome : MeasurableSet home)
    (hU : MeasurableSet U) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x)
    (target : ℝ) :
    let eligible := canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k)
    (∫⁻ z, ENNReal.ofReal |(readCount home U z).toReal - target| ∂closed α q) +
      ENNReal.ofReal (α : ℝ) * deletion α q home U univ ≤
    (∫⁻ p, ENNReal.ofReal |eligible p - target| + ENNReal.ofReal (eligible p)
      ∂canonicalMarkedLoopMeasure b v T α) := by
  intro eligible
  let d (x : ℝ≥0∞) := ENNReal.ofReal |x.toReal - target|
  let f (x : ℝ≥0∞) := d x + x
  have hd : Measurable d := (ENNReal.measurable_toReal.sub measurable_const).abs.ennreal_ofReal
  have hf : Measurable f := hd.add measurable_id
  have hMono ⦃x y : ℝ≥0∞⦄ (hxy : x ≤ y) (hy : y ≠ ∞) : f x ≤ f y := by
    have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
    have h := abs_sub_le x.toReal y.toReal target
    rw [abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hy hxy))] at h
    have hReal : |x.toReal - target| + x.toReal ≤ |y.toReal - target| + y.toReal := by linarith only [h]
    have hFinal := ENNReal.ofReal_le_ofReal hReal
    rwa [ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
      ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy] at hFinal
  have h := wholePeriodCanonicalObservedMoment_le_eligible b T k v r reg clearance cap visitors hZ α (home := home) hU
    hRange hr hε hq hq₁ hScale hSmall hMean hf hMono
  rw [← lintegral_warmTransportClosedEnvironment_observed_eq_moment b T k v r reg clearance cap visitors
    α q hHome hU hf] at h
  have hObs : Measurable (readCount home U) :=
    measurable_warmTransportEnvironmentObservedTerminalCount b T k r hHome hU
  have hD : Measurable (fun z ↦ d (readCount home U z)) := hd.comp hObs
  have hMass :
      (∫⁻ z, readCount home U z ∂closed α q) = ENNReal.ofReal (α : ℝ) * deletion α q home U univ :=
    (lintegral_warmTransportClosedEnvironment_observed_eq_moment b T k v r reg clearance cap visitors
      α q hHome hU measurable_id).trans
      (wholePeriodCanonicalObservedMoment_id_eq_terminalDeletion b T k v r reg clearance cap visitors hα q
        home U hHome hU)
  change (∫⁻ z, d (readCount home U z) + readCount home U z ∂closed α q) ≤ _ at h
  rw [lintegral_add_left hD, hMass] at h
  have hNonneg (p : CanonicalMarkedLoopSample b) : 0 ≤ eligible p := by
    unfold eligible canonicalTerminalEligibleCount
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hRound (p : CanonicalMarkedLoopSample b) : (ENNReal.ofReal (eligible p)).toReal = eligible p :=
    ENNReal.toReal_ofReal (hNonneg p)
  change (∫⁻ z, d (readCount home U z) ∂closed α q) + ENNReal.ofReal (α : ℝ) * deletion α q home U univ ≤
    ∫⁻ p, f (ENNReal.ofReal (eligible p)) ∂canonicalMarkedLoopMeasure b v T α at h
  simpa only [f, d, hRound] using h

end
end BoseEinstein

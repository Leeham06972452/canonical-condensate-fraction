import BoseEinstein.WarmTransportObservedDeviation

/-! # Observed warm terminal density in the probability environment -/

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

set_option maxHeartbeats 1900000 in
/-- The actual observed terminal density has the original eligible-count
deviation and the deficit of the exact retained mean. -/
theorem integral_abs_warmTransportObservedDensity_sub_le
    (hZ : 0 < interactionPartitionFunction b v T)
    (α : Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) {home U : Set X} (hHome : MeasurableSet home)
    (hU : MeasurableSet U) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors ε x x)
    {target eligibleError deficit : ℝ} :
    let V := (volume : Measure X).real U
    let D := (α : ℝ) * V
    let eligible := canonicalTerminalEligibleCount b U (halfPieces k) (halfPieces k)
    0 < V →
    (∫ p, |eligible p / D - target| ∂canonicalMarkedLoopMeasure b v T α) ≤ eligibleError →
    target - deficit ≤ (deletion α q home U univ).toReal / V →
    (∫ z, |(readCount home U z).toReal / D - target| ∂closed α q) ≤ 2 * eligibleError + deficit := by
  intro V D eligible hV hEligible hRetained
  let ν := canonicalMarkedLoopMeasure b v T α
  let μ := closed α q
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (markLaw (ι := Fin b.particles) α) := by unfold markLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν canonicalMarkedLoopMeasure; infer_instance
  have hD : 0 < D := mul_pos hα hV
  let a := D * target
  let E (p : CanonicalMarkedLoopSample b) := |eligible p - a|
  let G (z : WarmTransportClosedEnvironment b T k) := |(readCount home U z).toReal - a|
  have hBounds (p : CanonicalMarkedLoopSample b) : 0 ≤ eligible p ∧ eligible p ≤ (b.particles : ℝ) := by
    unfold eligible canonicalTerminalEligibleCount
    have hI (i : Fin b.particles) :
        ({m | Eligible p.1.1 (halfPieces k) m i} : Set (Fin b.particles → Bool)).indicator
          (1 : (Fin b.particles → Bool) → ℝ) p.2 ∈ Icc 0 1 := by
      by_cases h : Eligible p.1.1 (halfPieces k) p.2 i <;> simp [Set.indicator, h]
    refine ⟨Finset.sum_nonneg (fun i _ ↦ (hI i).1), ?_⟩
    calc
      _ ≤ ∑ _i ∈ canonicalTerminalLongLabels b U (halfPieces k) p.1, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hI i).2
      _ = ((canonicalTerminalLongLabels b U (halfPieces k) p.1).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles)
  have hInt : Integrable eligible ν :=
    (integrable_const (b.particles : ℝ)).mono'
      (measurable_canonicalTerminalEligibleCount b hU _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hBounds p).1]
        exact (hBounds p).2)
  have hEI : Integrable E ν := (hInt.sub (integrable_const a)).abs
  have hGMeas : Measurable G :=
    ((measurable_warmTransportEnvironmentObservedTerminalCount b T k r hHome hU).ennreal_toReal.sub
      measurable_const).abs
  have hEMeas : Measurable E :=
    ((measurable_canonicalTerminalEligibleCount b hU _ _).sub measurable_const).abs
  have h := lintegral_warmTransportObservedTerminalDeviation_add_retained_le b T k v r reg clearance cap visitors
    hZ α hα hHome hU hRange hr hε hq hq₁ hScale hSmall hMean a
  change (∫⁻ z, ENNReal.ofReal (G z) ∂μ) + ENNReal.ofReal (α : ℝ) * deletion α q home U univ ≤
    ∫⁻ p, ENNReal.ofReal (E p) + ENNReal.ofReal (eligible p) ∂ν at h
  rw [lintegral_add_left hEMeas.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hEI (Filter.Eventually.of_forall fun p ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun p ↦ (hBounds p).1)] at h
  have hFin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h
  obtain ⟨hGF, hMassF⟩ := ENNReal.add_ne_top.mp hFin
  have hGToReal := integral_toReal (μ := μ) hGMeas.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  have hG₀ (z : WarmTransportClosedEnvironment b T k) : 0 ≤ G z := abs_nonneg _
  have hGI : (∫ z, G z ∂μ) = (∫⁻ z, ENNReal.ofReal (G z) ∂μ).toReal := by
    simpa only [ENNReal.toReal_ofReal (hG₀ _)] using hGToReal
  have hReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hGF hMassF, ← hGI, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun p ↦ (hBounds p).1)] at hReal
  have hN (x : ℝ) : |x / D - target| = |x - a| / D := calc
    _ = |(x - a) / D| := by
      congr 1
      dsimp only [a]
      field_simp [hD.ne']
    _ = _ := by rw [abs_div, abs_of_pos hD]
  simp_rw [hN, integral_div] at hEligible ⊢
  have hE := (div_le_iff₀ hD).1 hEligible
  have hPop : (∫ p, eligible p ∂ν) ≤ a + ∫ p, E p ∂ν := by
    have hPoint (p : CanonicalMarkedLoopSample b) : eligible p ≤ a + E p := by
      exact (sub_le_iff_le_add'.1 (le_abs_self (eligible p - a)))
    have hI := integral_mono hInt ((integrable_const a).add hEI) hPoint
    change (∫ p, eligible p ∂ν) ≤ (∫ p, a + E p ∂ν) at hI
    rw [integral_add (integrable_const a) hEI, integral_const, probReal_univ, one_smul] at hI
    exact hI
  have hRet := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV).1 hRetained) hα.le
  have hRet' : D * (target - deficit) ≤ (α : ℝ) * (deletion α q home U univ).toReal := by
    dsimp only [D]
    convert hRet using 1
    ring
  apply (div_le_iff₀ hD).2
  dsimp only [a] at hPop
  nlinarith only [hReal, hE, hPop, hRet']

end
end BoseEinstein

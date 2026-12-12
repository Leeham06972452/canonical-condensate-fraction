import BoseEinstein.CanonicalTerminalEligibleSupply
import BoseEinstein.CanonicalWholePeriodEligibleDiameter
import BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
import BoseEinstein.DeletionTransportEndpointIntensity

/-! # Measured terminal-count losses and calibration of the endpoint intensity -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment
open scoped ENNReal Classical

noncomputable section

variable {Ω I : Type*} [ambient : MeasurableSpace Ω] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem integrable_terminalCountDensity (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : Ω → Finset I) (hS : Measurable (fun ω ↦ (S ω).card)) {D : ℝ} (hD : 0 < D) :
    Integrable (fun ω ↦ ((S ω).card : ℝ) / D) ν := by
  have hMeas : Measurable (fun ω ↦ ((S ω).card : ℝ) / D) :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hS).div_const D
  apply Integrable.of_bound hMeas.aestronglyMeasurable ((Fintype.card I : ℝ) / D)
  exact ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((S ω).card : ℝ) / D)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hD.le

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- From the observed local eligible population to the retained one.
The loss on a failed neighborhood is controlled by its probability and
the eligible population's measured mean absolute deviation. The positive
selection loss is relative to the same local population. -/
theorem terminalRetainedCount_error_of_measured_losses
    (eligible short retained recorded : Ω → Finset I) (bad : Set Ω) (hBad : MeasurableSet bad)
    {D e supplyError diameterError selection : ℝ} (hD : 0 < D) (hSelection₀ : 0 ≤ selection)
    (hEligible : Measurable (fun ω ↦ (eligible ω).card))
    (hRetained : Measurable (fun ω ↦ (retained ω).card))
    (hDiameter : Measurable (fun ω ↦ (eligible ω \ short ω).card))
    (hRecorded : Measurable (fun ω ↦ (short ω ∩ recorded ω).card))
    (hSets : ∀ᵐ ω ∂ν, short ω ⊆ eligible ω ∧ retained ω ⊆ eligible ω ∧
      (ω ∉ bad → short ω \ recorded ω ⊆ retained ω))
    (hSupply : (∫ ω, |((eligible ω).card : ℝ) / D - e| ∂ν) ≤ supplyError)
    (hLarge : (∫ ω, ((eligible ω \ short ω).card : ℝ) / D ∂ν) ≤ diameterError)
    (hSelection : (∫ ω, ((short ω ∩ recorded ω).card : ℝ) / D ∂ν) ≤
      selection * ∫ ω, ((eligible ω).card : ℝ) / D ∂ν) :
    (∫ ω, |((retained ω).card : ℝ) / D - e| ∂ν) ≤
      2 * supplyError + diameterError + e * ν.real bad + selection * (e + supplyError) := by
  let E (ω : Ω) := ((eligible ω).card : ℝ) / D
  let R (ω : Ω) := ((retained ω).card : ℝ) / D
  let L (ω : Ω) := ((eligible ω \ short ω).card : ℝ) / D
  let X (ω : Ω) := ((short ω ∩ recorded ω).card : ℝ) / D
  let B := bad.indicator E
  have hEI : Integrable E ν := integrable_terminalCountDensity ν eligible hEligible hD
  have hRI : Integrable R ν := integrable_terminalCountDensity ν retained hRetained hD
  have hLI : Integrable L ν := integrable_terminalCountDensity ν _ hDiameter hD
  have hXI : Integrable X ν := integrable_terminalCountDensity ν _ hRecorded hD
  have hBI : Integrable B ν := hEI.indicator hBad
  have hIE : Integrable (fun ω ↦ |E ω - e|) ν := (hEI.sub (integrable_const _)).abs
  have hPert : (∫ ω, E ω ∂ν) ≤ e + supplyError := by
    have h := abs_integral_le_integral_abs (μ := ν) (f := fun ω ↦ E ω - e)
    rw [integral_sub hEI (integrable_const e), integral_const, probReal_univ, one_smul] at h
    linarith only [h, le_abs_self ((∫ ω, E ω ∂ν) - e), hSupply]
  have hFreeze : (∫ ω, B ω ∂ν) ≤ e * ν.real bad + supplyError := by
    let b₁ : Ω → ℝ := bad.indicator (fun _ ↦ e)
    have hB₁ : Integrable b₁ ν := (integrable_const _).indicator hBad
    have hDom : ∀ ω, B ω ≤ b₁ ω + |E ω - e| := by
      intro ω
      by_cases hb : ω ∈ bad
      · simp only [B, b₁, indicator_of_mem hb]
        linarith only [le_abs_self (E ω - e)]
      · simp only [B, b₁, indicator_of_notMem hb, zero_add, abs_nonneg]
    calc
      _ ≤ ∫ ω, b₁ ω + |E ω - e| ∂ν := integral_mono hBI (hB₁.add hIE) hDom
      _ = e * ν.real bad + (∫ ω, |E ω - e| ∂ν) := by
        rw [integral_add hB₁ hIE, integral_indicator_const _ hBad, smul_eq_mul, mul_comm (ν.real bad)]
      _ ≤ _ := by
        change (∫ ω, |E ω - e| ∂ν) ≤ supplyError at hSupply
        linarith only [hSupply]
  have hPoint : ∀ᵐ ω ∂ν, |R ω - e| ≤ |E ω - e| + L ω + B ω + X ω := by
    filter_upwards [hSets] with ω hω
    obtain ⟨hSh, hRe, hPass⟩ := hω
    have hRE : R ω ≤ E ω := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hRe)) hD.le
    have hLoss : E ω - R ω ≤ L ω + B ω + X ω := by
      by_cases hb : ω ∈ bad
      · rw [show B ω = E ω from indicator_of_mem hb E]
        have hR : 0 ≤ R ω := by dsimp only [R]; positivity
        have hL : 0 ≤ L ω := by dsimp only [L]; positivity
        have hX : 0 ≤ X ω := by dsimp only [X]; positivity
        linarith only [hR, hL, hX]
      · have hShort := Finset.card_sdiff_of_subset hSh
        have hCount := Finset.card_sdiff_add_card_inter (short ω) (recorded ω)
        have hKeep := Finset.card_le_card (hPass hb)
        have hNat : (eligible ω).card ≤ (retained ω).card +
            (eligible ω \ short ω).card + (short ω ∩ recorded ω).card := by omega
        have hm := div_le_div_of_nonneg_right (Nat.cast_le.mpr hNat : (_ : ℝ) ≤ _) hD.le
        rw [Nat.cast_add, Nat.cast_add, add_div, add_div] at hm
        rw [show B ω = 0 from indicator_of_notMem hb E]
        change E ω ≤ R ω + L ω + X ω at hm
        linarith only [hm]
    have h := abs_sub_le (R ω) (E ω) e
    rw [abs_of_nonpos (sub_nonpos.mpr hRE), neg_sub] at h
    linarith only [h, hLoss]
  calc
    _ ≤ ∫ ω, |E ω - e| + L ω + B ω + X ω ∂ν :=
      integral_mono_ae (hRI.sub (integrable_const e)).abs (((hIE.add hLI).add hBI).add hXI) hPoint
    _ = (∫ ω, |E ω - e| ∂ν) + (∫ ω, L ω ∂ν) + (∫ ω, B ω ∂ν) + ∫ ω, X ω ∂ν := by
      have h₁ := integral_add hIE hLI
      have h₂ := integral_add (hIE.add hLI) hBI
      have h₃ := integral_add ((hIE.add hLI).add hBI) hXI
      simp only [Pi.add_apply] at h₁ h₂ h₃
      rw [h₃, h₂, h₁]
    _ ≤ _ := by
      have hX := hSelection.trans (mul_le_mul_of_nonneg_left hPert hSelection₀)
      change (∫ ω, L ω ∂ν) ≤ diameterError at hLarge
      change (∫ ω, X ω ∂ν) ≤ selection * (e + supplyError) at hX
      linarith only [hSupply, hLarge, hFreeze, hX]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Calibrate the normalized unary intensity with the true observed
retained count, including the sitewise Gibbs section replacement error. -/
theorem terminalEndpointIntensity_error_of_measured_losses
    {m : MeasurableSpace Ω} (hm : m ≤ ambient)
    (eligible short retained recorded labels : Ω → Finset I)
    (bad : Set Ω) (hBad : @MeasurableSet Ω ambient bad) (T : Set X) (f : Ω → I → X → ℝ) (q : I → Ω → ℝ)
    {α e supplyError diameterError selection ε : ℝ} {n : ℕ}
    (hα : 0 < α) (hT : 0 < μ.real T) (hSelection₀ : 0 ≤ selection) (hε : 0 ≤ ε)
    (hEligible : @Measurable Ω ℕ ambient _ (fun ω ↦ (eligible ω).card))
    (hRetained : @Measurable Ω ℕ ambient _ (fun ω ↦ (retained ω).card))
    (hDiameter : @Measurable Ω ℕ ambient _ (fun ω ↦ (eligible ω \ short ω).card))
    (hRecorded : @Measurable Ω ℕ ambient _ (fun ω ↦ (short ω ∩ recorded ω).card))
    (hSets : ∀ᵐ ω ∂ν, short ω ⊆ eligible ω ∧ retained ω ⊆ eligible ω ∧
      (ω ∉ bad → short ω \ recorded ω ⊆ retained ω))
    (hSupply : (∫ ω, |((eligible ω).card : ℝ) / (α * μ.real T) - e| ∂ν) ≤ supplyError)
    (hLarge : (∫ ω, ((eligible ω \ short ω).card : ℝ) / (α * μ.real T) ∂ν) ≤ diameterError)
    (hSelection : (∫ ω, ((short ω ∩ recorded ω).card : ℝ) / (α * μ.real T) ∂ν) ≤
      selection * ∫ ω, ((eligible ω).card : ℝ) / (α * μ.real T) ∂ν) :
    let p i ω := if i ∈ labels ω then ∫ x in T, f ω i x ∂μ else 0
    (∀ i, Integrable (p i) ν) →
    (∀ᵐ ω ∂ν, (labels ω).card ≤ n ∧ ∀ i, |q i ω - p i ω| ≤ if i ∈ labels ω then ε else 0) →
    ν[(fun ω ↦ ((retained ω).card : ℝ) / (α * μ.real T)) | m] =ᵐ[ν]
      (fun ω ↦ (∑ i, q i ω) / (α * μ.real T)) →
    (∫ ω, |deletionEndpointIntensity (μ := μ) (labels ω) T α (f ω) - e| ∂ν) ≤
      2 * supplyError + diameterError + e * ν.real bad + selection * (e + supplyError) +
        (n : ℝ) * ε / (α * μ.real T) := by
  intro p hp hCaps hConditional
  let : MeasurableSpace Ω := ambient
  let observed (ω : Ω) := ((retained ω).card : ℝ) / (α * μ.real T)
  have hObs : Integrable observed ν := integrable_terminalCountDensity ν retained hRetained (mul_pos hα hT)
  have hCalibrated := deletionEndpointIntensity_integral_abs_sub_le ν hm observed hObs labels q p (e := e)
    hα hT hε hp hCaps hConditional
  have hLoss := terminalRetainedCount_error_of_measured_losses ν eligible short retained recorded bad hBad
    (mul_pos hα hT) hSelection₀ hEligible hRetained hDiameter hRecorded hSets hSupply hLarge hSelection
  have hEq (ω : Ω) : (∑ i, p i ω) = ∑ i ∈ labels ω, ∫ x in T, f ω i x ∂μ := by
    simp only [p, ← Finset.sum_filter, Finset.filter_univ_mem]
  simp only [hEq] at hCalibrated
  exact hCalibrated.trans (add_le_add hLoss le_rfl)

end
end BoseEinstein

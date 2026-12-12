import BoseEinstein.CanonicalPhysicalWeylData
import BoseEinstein.PeriodicWeylThermodynamicLimit
import BoseEinstein.PeriodicWeylEntropyScale
import BoseEinstein.CanonicalHusimiLowFieldPhaseLimit
import BoseEinstein.CanonicalHusimiLowFieldFourthMoment
import BoseEinstein.ThermalCovarianceColdLimit

/-!
# Canonical physical Weyl limit with a fixed-radius low field
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The reference inverse temperature controls both the ideal entropy
comparison and the thermal covariance of the actual canonical Gibbs state. -/
theorem tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments_of_covariance
    {ι : Type*} {l : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {β₀ heatLimit ρ C d : ℝ}
    (h₀ : 0 < β₀) (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i)
    (hm : ∀ i, 0 < m i)
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hThermal : Tendsto (fun i ↦ thermalWeylCovariance (b i).side (β i) (m i) (r i) (P i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l (𝓝 heatLimit))
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 ((∫ u : Circle, husimiFieldPhase (thermalFourierAmplitude f 0) ((u : ℂ) * (Real.sqrt d : ℂ))
          ∂husimiPhaseHaar) * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 - heatLimit) : ℂ))) := by
  intro s S T μ hD hLower hUpper
  have hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary :=
    Eventually.of_forall (fun i ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary
      (b i) (v i) (τ i) (hZ i))
  have hEnergy : ∀ᶠ i in l, (s i).energy / (b i).side.val ^ 3 ≤ C :=
    hBulk.mono (fun i hi ↦ canonicalPhysicalSectorTrial_energy_density_le (b i) (v i) (τ i) (hZ i) hi)
  have hE := tendsto_physicalWeylReplacementCost_of_normalizedDefect h₀ hr hr₀
    (fun i ↦ ENNReal.toReal_nonneg (a := ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i))))) hD f
  have hLow := tendsto_husimiLowFieldCharacteristic_circle_of_moments s S T
    (thermalFourierAmplitude f 0) hd h₂ h₄
    (Eventually.of_forall (fun i ↦ (s i).integrable_husimiLowField_norm_four (S i) (T i))) hLower hUpper
  apply tendsto_periodicWeylExpectation_physicalProbe_of_lowField_of_covariance s hStat h₀ hL hβ₀ hm hr hr₀ hP hrP
    hρ hEnergy hf hSupp hf₂ hThermal
  · simpa only [SectorSpectralTrial.asFockTrial_idealEntropyDefect] using hE
  · exact hLow

/-- At finite positive reference inverse temperature, the covariance limit
is the continuum Bose covariance in the physical momentum units. -/
theorem tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments
    {ι : Type*} {l : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {β₀ βlim ρ C d : ℝ}
    (h₀ : 0 < β₀) (hβlim : 0 < βlim) (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ : Tendsto β l (𝓝 βlim)) (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 ((∫ u : Circle, husimiFieldPhase (thermalFourierAmplitude f 0) ((u : ℂ) * (Real.sqrt d : ℂ))
          ∂husimiPhaseHaar) * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 -
        continuumThermalWeylCovariance βlim (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ))) :=
  tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments_of_covariance b v τ hZ h₀ hd hL
    hβ₀ hm hr hr₀ hP hrP hρ hBulk hf hSupp hf₂
    (tendsto_thermalWeylCovariance_smoothCompactSupport hL hβlim hβ (fun i ↦ (hm i).le) hm₀ hr hr₀ hP hf hSupp)
    h₂ h₄

/-- At diverging reference inverse temperature the exact physical periodic
characteristic retains the vacuum factor and the limiting low-field phase. -/
theorem tendsto_canonicalPhysicalWeylExpectation_cold_of_referenceEntropy_and_lowMoments
    {ι : Type*} {l : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {ρ C d : ℝ} (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hβ : Tendsto β l atTop)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 ((∫ u : Circle, husimiFieldPhase (thermalFourierAmplitude f 0) ((u : ℂ) * (Real.sqrt d : ℂ))
          ∂husimiPhaseHaar) * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2) : ℂ))) := by
  have hThermal := tendsto_thermalWeylCovariance_cold_fourier hL hβ (fun i ↦ (hm i).le) hm₀ hr hr₀ hP
    (hf.continuous.integrable_of_hasCompactSupport hSupp)
  simpa only [sub_zero] using
    tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments_of_covariance b v τ hZ
      (β₀ := 1) one_pos hd hL (hβ.eventually_ge_atTop 1) hm hr hr₀ hP hrP hρ hBulk hf hSupp hf₂ hThermal h₂ h₄

/-- The specialization with the reference inverse temperature chosen to be
the reciprocal of the canonical temperature. -/
theorem tendsto_canonicalPhysicalWeylExpectation_of_entropy_and_lowMoments
    {ι : Type*} {l : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {m r P : ι → ℝ} {β₀ βlim ρ C d : ℝ}
    (h₀ : 0 < β₀) (hβlim : 0 < βlim) (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ : Tendsto (fun i ↦ (τ i).val⁻¹) l (𝓝 βlim)) (hβ₀ : ∀ᶠ i in l, β₀ ≤ (τ i).val⁻¹)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (τ i).val⁻¹ (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 ((∫ u : Circle, husimiFieldPhase (thermalFourierAmplitude f 0) ((u : ℂ) * (Real.sqrt d : ℂ))
          ∂husimiPhaseHaar) * (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 -
        continuumThermalWeylCovariance βlim (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ))) :=
  tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments b v τ hZ h₀ hβlim hd hL
    hβ hβ₀ hm hm₀ hr hr₀ hP hrP hρ hBulk hf hSupp hf₂ h₂ h₄

end
end BoseEinstein


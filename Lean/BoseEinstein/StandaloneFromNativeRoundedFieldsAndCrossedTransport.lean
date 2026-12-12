import BoseEinstein.StandaloneFromNativeRoundedFields
import BoseEinstein.WarmTransportRoundedCrossedTerminalMiddle

/-! The native rounded fields use the exact physical terminal comparison. -/

namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

/-- The native rounded field inputs imply the standalone theorem and
corollary with the physical rounded deletion comparison supplied internally. -/
theorem standaloneTheorem1_and_corollary2_of_nativeRoundedFields_with_crossedTransport
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hAttractive : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ico (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ D ≥ (0 : ℝ), ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → 0 < gain →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain))
    (hColdQuarter : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ ε > 0, ∃ density > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S ε μ density))
    (hWarmQuarterAux : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ D ≥ (0 : ℝ), ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain))
    (hWarmFine : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ δ > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance))
    : StandaloneTheorem1 ∧ StandaloneCorollary2 :=
  standaloneTheorem1_and_corollary2_of_nativeRoundedFields hBase hContract hζ hζ₁ hζb
    hAttractive hColdQuarter hWarmQuarterAux hWarmFine
    (roundedWarmCrossedTerminalMeshComparison base (by omega) hBase hContract)

end BoseEinstein

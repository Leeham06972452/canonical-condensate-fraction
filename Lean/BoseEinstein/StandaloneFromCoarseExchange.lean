import BoseEinstein.ExchangeNativeCoarseFields
import BoseEinstein.StandaloneFromNativeRoundedFieldsAndCrossedTransport

/-! # The standalone result from the common physical exchange and quarter estimates -/

namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

/-- A single physical coarse exchange supplies both sign choices in the
standalone proof. The cold active density and warm filling and fine
occupancy estimates use the original rounded quarter probes. -/
theorem standaloneTheorem1_and_corollary2_of_coarseExchange
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hExchange : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ico (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
        CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ)
    (hColdQuarter : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ ε > 0, ∃ density > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S ε μ density))
    (hWarmFine : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ δ > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance)) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_nativeRoundedFields_with_crossedTransport
    hBase hContract hζ hζ₁ hζb ?_ hColdQuarter ?_ hWarmFine
  · intro v ρ T hρ hρ₀ θ hθ hTemp
    obtain ⟨D, hD, hCoarse⟩ := hExchange v ρ T hρ hρ₀ θ hθ hTemp
    refine ⟨D, hD, fun {l₀ gain} hl₀ hl₁ _ ↦ ?_⟩
    exact (eventually_nativeRoundedFields_of_coarseExchange v ρ T hρ base ζ
      (hCoarse l₀ ⟨hl₀, hl₁⟩) gain).mono (fun _ _ _ _ _ _ _ h ↦ h.1)
  · intro v ρ T hρ hρ₀ θ hθ hTemp
    obtain ⟨D, hD, hCoarse⟩ := hExchange v ρ T hρ hρ₀ θ ⟨hθ.1.le, hθ.2⟩ hTemp
    refine ⟨D, hD, fun {l₀ gain} hl₀ hl₁ _ ↦ ?_⟩
    exact (eventually_nativeRoundedFields_of_coarseExchange v ρ T hρ base ζ
      (hCoarse l₀ ⟨hl₀, hl₁⟩) gain).mono (fun _ _ _ _ _ _ _ h ↦ h.2)

end BoseEinstein

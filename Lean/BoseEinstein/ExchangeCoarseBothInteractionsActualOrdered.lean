import BoseEinstein.ExchangeCoarseBothInteractionsOrdered
import BoseEinstein.ExchangeCoarseUpperBoundedActualOneColor

/-! The actual ordered coarse auxiliary for both original interactions. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

/-- The actual simultaneous exchange gives the common physical coarse input
in density-one units for both interactions and all subcritical regimes. -/
theorem exists_eventually_canonicalCoarseExchangeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0)) (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ :=
  exists_eventually_coarseExchange_of_boundedOneColor (fun _ hR _ hβstar ↦
    exists_boundedUpperCoarseOneColor (zero_le_one.trans hR) hβstar) v ρ T hρ hρ₀ θ hθ hTemp

/-- The exact native rounded-field auxiliaries follow on the original
geometry for both the attractive and repulsive probes. -/
theorem exists_eventually_nativeRoundedFields
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0)) (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) (coarseMultiplier : ℝ := 4) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ gain : ℝ,
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ K μ _ S ↦ ColdRoundedWitnessNativeAuxiliary D l₀ gain b w τ K μ S ∧
          WarmRoundedQuarterNativeAuxiliary D l₀ gain b w τ K μ S) coarseMultiplier := by
  obtain ⟨D, hD, hExchange⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ hρ₀ θ hθ hTemp
  exact ⟨D, hD, fun l₀ hl₀ gain ↦ eventually_nativeRoundedFields_of_coarseExchange
    v ρ T hρ base ζ (hExchange l₀ hl₀) gain coarseMultiplier⟩

end BoseEinstein

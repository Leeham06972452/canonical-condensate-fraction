import BoseEinstein.StandaloneFromOrderedColdFields
import BoseEinstein.WarmTransportDeletionFromSelectedFilling
import BoseEinstein.ExchangeCoarseBothInteractionsActualOrdered
import BoseEinstein.ColdNativeHealingClockCases

/-! The standalone reduction at the coarse scales selected for each temperature regime. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

private theorem exists_eventually_nativeCoarseExchange
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0)) (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ D ≥ 0, EventuallyNativeCoarseExchange D v ρ T hρ := by
  obtain ⟨D, hD, h⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ hρ₀ θ hθ hTemp
  exact ⟨D, hD, fun {l₀} hl₀ hl₁ ↦ h l₀ ⟨hl₀, hl₁⟩⟩

/-- The physical upper exchange reduces the manuscript statements to the
cold quarter density and warm lower filling. Each regime may select its
coarse scale before the nested nominal, dilute and thermodynamic limits. -/
theorem standaloneTheorem1_and_corollary2_of_selectedCoarseExchange
    (hColdQuarter : ∀ {base : ℕ}, 30 < base → ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → (base : ℝ) ^ ζ = 2 →
      ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ColdHealingClockCase v ρ T hρ →
      ∃ coarseMultiplier ≥ 4, ∃ ε > 0, ∃ density > 0,
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S ε μ density) coarseMultiplier)
    (hWarmFilling : ∀ {base : ℕ}, 30 < base → ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → (base : ℝ) ^ ζ = 2 →
      ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ coarseFactor : ℕ, 0 < coarseFactor ∧ ∃ δ > 0, ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
          (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
            (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)))) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  obtain ⟨base, ζ, hBase, hContract, hζ, hζ₁, hζb⟩ := exists_coldRoutingBase_exponent_lt_one
  have hb₀ : 0 < base := by omega
  refine standaloneTheorem1_and_corollary2_of_coldEndpoint_and_warmRectangles
    (eventually_openCycleEndpointAverage_ge_of_coldHealingClockCases ?_) ?_
  · intro v ρ T hρ hρ₀ hCold hCase
    obtain ⟨A, hA, ε, hε, density, hDensity, hQuarter⟩ :=
      hColdQuarter hBase hζ hζ₁ hζb v ρ T hρ hρ₀ hCold hCase
    obtain ⟨D, hD, hAux⟩ := exists_eventually_nativeCoarseExchange v ρ T hρ hρ₀ 0 ⟨le_rfl, zero_lt_one⟩ hCold
    obtain ⟨l₀, gain, mass, hl₀, hl₁, hg, hm, hp⟩ :=
      exists_ordered_coldNativeUpperSparsePressureBound_of_auxiliary v ρ T hρ
        (hρ₀.mono_right nhdsWithin_le_nhds) hCold hb₀ hζ hζ₁ hD A
    have hAttractive := (eventually_nativeRoundedFields_of_coarseExchange v ρ T hρ base ζ
      (hAux hl₀ hl₁.le) gain A).mono (fun _ _ _ _ _ _ _ h ↦ h.1)
    exact eventually_openCycleEndpointAverage_ge_of_orderedColdFields_atScale v ρ T hρ hρ₀ hCold
      hBase hContract hζ hζb hA hg hm hε hDensity (hp hAttractive) hQuarter
  · intro v ρ T hρ hρ₀ θ hθ hWarm
    obtain ⟨D, hD, hAux⟩ := exists_eventually_nativeCoarseExchange v ρ T hρ hρ₀ θ ⟨hθ.1.le, hθ.2⟩ hWarm
    obtain ⟨A, hA, δ, hδ, hFill⟩ := hWarmFilling hBase hζ hζ₁ hζb v ρ T hρ hρ₀ θ hθ hWarm
    obtain ⟨B, L, hB, hL, hVariation⟩ := belowCriticalWarmDeletionVariation_of_selectedActiveFilling
      v ρ T hρ (hρ₀.mono_right nhdsWithin_le_nhds) hθ hWarm hA hBase hContract hζ hζ₁ hζb hD hδ hAux hFill
    exact belowCriticalWarmRectangleBounds_of_roundedTerminalDeletionVariation v ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hθ.1 hθ.2 hWarm hB L hL hVariation

end BoseEinstein

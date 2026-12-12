import BoseEinstein.ColdNativeUniformPathWitness
import BoseEinstein.StandaloneFromSparsePressuresAndDeletionVariation

/-! # The standalone reduction from independently ordered cold estimates -/

namespace BoseEinstein

open Filter Set
open scoped Topology

/-- The contraction geometry can be chosen with a sparse exponent strictly
below one, as required by the density and pressure inputs. -/
theorem exists_coldRoutingBase_exponent_lt_one :
    ∃ (base : ℕ) (ζ : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
      0 ≤ ζ ∧ ζ < 1 ∧ (base : ℝ) ^ ζ = 2 := by
  obtain ⟨base, ζ, hBase, hContract, hζ, hPower⟩ := exists_coldRoutingBase_exponent
  have hReal : (30 : ℝ) < base := by exact_mod_cast hBase
  have hSmall : ζ < 1 := by
    by_contra! hLarge
    have hBound := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ base by linarith) hLarge
    rw [Real.rpow_one, hPower] at hBound
    linarith
  exact ⟨base, ζ, hBase, hContract, hζ, hSmall, hPower⟩

/-- The ordered pressure and quarter-density estimates give the cold physical
endpoint on any common admissible coarse scale. -/
theorem eventually_openCycleEndpointAverage_ge_of_orderedColdFields_atScale
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    {gain mass ε density coarseMultiplier : ℝ} (hCoarse : 4 ≤ coarseMultiplier)
    (hGain : 0 < gain) (hMass : 0 ≤ mass) (hε : 0 < ε) (hDensity : 0 < density)
    (hAttractive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b f τ S gain μ mass) coarseMultiplier)
    (hRepulsive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b f τ S ε μ density) coarseMultiplier) :
    ∀ tolerance > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - tolerance)) ≤ openCycleEndpointAverage b v (T i) := by
  obtain ⟨a, ha, h⟩ := exists_belowCriticalColdUniformPathWitness_of_sparsePressures v ρ T hρ
    (hρ₀.mono_right nhdsWithin_le_nhds) hCold (by omega : 0 < base)
    (belowCriticalColdSparsePressures_of_orderedFields hGain hMass hε hDensity hAttractive hRepulsive)
  exact eventually_openCycleEndpointAverage_ge_of_coldSubperiodStatistics_atScale v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha hCoarse h.statistics

/-- The ordered cold field estimates on the original coarse scale give the
physical endpoint at zero limiting reduced temperature. -/
theorem eventually_openCycleEndpointAverage_ge_of_orderedColdFields
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    {gain mass ε density : ℝ}
    (hGain : 0 < gain) (hMass : 0 ≤ mass) (hε : 0 < ε) (hDensity : 0 < density)
    (hAttractive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b f τ S gain μ mass))
    (hRepulsive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b f τ S ε μ density)) :
    ∀ tolerance > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - tolerance)) ≤ openCycleEndpointAverage b v (T i) :=
  eventually_openCycleEndpointAverage_ge_of_orderedColdFields_atScale v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb le_rfl hGain hMass hε hDensity hAttractive hRepulsive

/-- Each cold sequence may choose a common coarse scale for its independently
ordered attractive pressure and repulsive density estimates. -/
theorem standaloneTheorem1_and_corollary2_of_selectedOrderedColdFields_and_warmDeletionVariation
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hColdFields : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ coarseMultiplier ≥ 4, ∃ gain > 0, ∃ mass ≥ 0, ∃ ε > 0, ∃ density > 0,
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b f τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b f τ S gain μ mass) coarseMultiplier ∧
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b f τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b f τ S ε μ density) coarseMultiplier)
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmDeletionVariation v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_coldEndpoint_and_warmRectangles ?_ ?_
  · intro v ρ T hρ hρ₀ hCold
    obtain ⟨coarseMultiplier, hCoarse, gain, hGain, mass, hMass, ε, hε, density, hDensity, hPressure, hQuarter⟩ :=
      hColdFields v ρ T hρ hρ₀ hCold
    exact eventually_openCycleEndpointAverage_ge_of_orderedColdFields_atScale v ρ T hρ hρ₀ hCold
      hBase hContract hζ hζb hCoarse hGain hMass hε hDensity hPressure hQuarter
  · intro v ρ T hρ hρ₀ θ hθ hRatio
    obtain ⟨B, L, hB, hL, hVariation⟩ := hWarm v ρ T hρ hρ₀ θ hθ hRatio
    exact belowCriticalWarmRectangleBounds_of_roundedTerminalDeletionVariation v ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hθ.1 hθ.2 hRatio hB L hL hVariation

/-- On a fixed admissible routing base, independently ordered cold field bounds
and the warm comparison of exact terminal deletion laws imply both manuscript
statements. The cold path premise is supplied by the uniform physical witness. -/
theorem standaloneTheorem1_and_corollary2_of_orderedColdFields_and_warmDeletionVariation
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hAttractive : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ gain > 0, ∃ mass ≥ 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b f τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b f τ S gain μ mass))
    (hRepulsive : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ ε > 0, ∃ density > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b f τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b f τ S ε μ density))
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmDeletionVariation v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_selectedOrderedColdFields_and_warmDeletionVariation
    hBase hContract hζ hζb ?_ hWarm
  intro v ρ T hρ hρ₀ hCold
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ := hAttractive v ρ T hρ hρ₀ hCold
  obtain ⟨ε, hε, density, hDensity, hQuarter⟩ := hRepulsive v ρ T hρ hρ₀ hCold
  exact ⟨4, le_rfl, gain, hGain, mass, hMass, ε, hε, density, hDensity, hPressure, hQuarter⟩

end BoseEinstein

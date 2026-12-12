import BoseEinstein.WarmSelectedQuarterFillingFilter
import BoseEinstein.ExchangeNativeRoundedSupportingInputs
import BoseEinstein.ExchangeFillingAuxiliaryTrialSelection
import BoseEinstein.ExchangeFillingPhysicalAuxiliaryLower

/-! Physical dilute, thermal, and healing scales for every selected filling test. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private densityDilation_scattering_data from BoseEinstein.CanonicalSupportAboveSaturation

noncomputable section

/-- Physical inverse temperature after the canonical density dilation. -/
theorem densityDilationTemperature_physicalInverse (ρ : ℝ) (hρ : 0 < ρ) (T : Temperature) :
    (densityDilationTemperature hρ T).val⁻¹ / rescaledKineticCoefficient = scaledInverseTemperature ρ T := by
  change ((scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹)⁻¹ / rescaledKineticCoefficient = _
  rw [inv_inv, mul_div_cancel_right₀ _ rescaledKineticCoefficient_pos.ne']

/-- Both subcritical thermal branches have the indicated limiting thermal
density. The inverse temperature diverges at zero reduced temperature. -/
theorem selectedFilling_thermalRegime
    (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
    let thermal (i : ℕ) := zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))
    Tendsto thermal atTop (𝓝 (θ ^ (3 / 2 : ℝ))) ∧
      ((∃ βlim : ℝ, 0 < βlim ∧ Tendsto β atTop (𝓝 βlim)) ∨ Tendsto β atTop atTop) := by
  intro β thermal
  refine ⟨(tendsto_idealDensities_of_reducedTemperature ρ T hρ hTemp).1, ?_⟩
  by_cases hθ₀ : θ = 0
  · have hNative := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ
      (by simpa only [hθ₀] using hTemp)
    have hScaled := hNative.const_mul_atTop (inv_pos.mpr rescaledKineticCoefficient_pos)
    refine Or.inr (hScaled.congr (fun i ↦ ?_))
    rw [mul_comm, ← div_eq_mul_inv]
    exact densityDilationTemperature_physicalInverse (ρ i) (hρ i) (T i)
  · have hθ' : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ₀)
    let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
    have hβlim : 0 < βlim := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ')
    exact Or.inl ⟨βlim, hβlim, (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ' hTemp).2⟩

/-- A selected family along the actual nested filter retains the common
dilute, healing and thermal limits and the exact interaction scaling. -/
theorem selectedFilling_filterRegime
    {I : Type} {l : Filter I} (index : I → ℕ × Box)
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hIndex : Tendsto index l (volumeThenDilute atTop ρ)) :
    let w (a : I) := v.densityDilation (hρ (index a).1)
    let u (a : I) := (w a).scatteringLength
    let K (a : I) := densityDilationHealingLength v (hρ (index a).1)
    let β (a : I) := scaledInverseTemperature (ρ (index a).1) (T (index a).1)
    let thermal (a : I) := zetaThreeHalves * β a ^ (-(3 / 2 : ℝ))
    Tendsto u l (𝓝 0) ∧ Tendsto K l atTop ∧ Tendsto thermal l (𝓝 (θ ^ (3 / 2 : ℝ))) ∧
      ((∃ βlim : ℝ, 0 < βlim ∧ Tendsto β l (𝓝 βlim)) ∨ Tendsto β l atTop) ∧
      (∀ a, confinementRange (w a) = confinementRange v / v.scatteringLength * u a) ∧
      (∀ a, u a * K a ^ 2 = 1) := by
  intro w u K β thermal
  have hIndex' := (tendsto_volumeThenDilute_fst atTop ρ).comp hIndex
  obtain ⟨hThermal, hRegime⟩ := selectedFilling_thermalRegime ρ T hρ hθ hTemp
  refine ⟨(densityDilation_scattering_data v ρ hρ hρ₀).1.comp hIndex',
    (tendsto_densityDilationHealingLength v ρ hρ hρ₀).comp hIndex', hThermal.comp hIndex', ?_, ?_, ?_⟩
  · rcases hRegime with ⟨βlim, hβlim, hβ⟩ | hβ
    · exact Or.inl ⟨βlim, hβlim, hβ.comp hIndex'⟩
    · exact Or.inr (hβ.comp hIndex')
  · intro a
    dsimp only [w, u]
    rw [confinementRange_densityDilation, Interaction.densityDilation,
      Interaction.scatteringLength_canonicalKineticDilation]
    field_simp [v.scatteringLength_pos.ne']
  · intro a
    have hU := (w a).scatteringLength_pos
    change u a * (Real.sqrt (u a))⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hU.le, mul_inv_cancel₀ hU.ne']

end
end BoseEinstein

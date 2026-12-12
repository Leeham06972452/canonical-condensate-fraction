import BoseEinstein.WarmQuarterPoissonNormalization

/-! Choose the warm thermal cutoff before the ordered pressure limits. -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ENNReal Topology
open private warmQuarter_scaledInverseTemperature_densityDilation warmQuarter_thermalDensity_eq
  from BoseEinstein.WarmQuarterPoissonNormalization

noncomputable section

/-- The cycle cutoff and tolerance can be chosen before the nominal,
dilute, and thermodynamic limits. They retain the required thermal
density after the finite cycle action and concentration losses. -/
theorem exists_eventually_warmQuarterThermalCutoffAndNormalization
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ gain err : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ))
    (hErr : 0 < err) :
    ∃ P : ℕ, 0 < P ∧ ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in dilute, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let τ := densityDilationTemperature (hρ i) (T i)
        0 < interactionPartitionFunction b (v.densityDilation (hρ i)) τ ∧ ρ i * P ≤ δ ∧
        θ ^ (3 / 2 : ℝ) - err ≤ (1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b τ P ∧
        ∀ (D : Set (Torus b.side)) (strength : ℝ), 0 ≤ strength → strength ≤ gain / nominal ^ 2 →
          strength * ((P : ℝ) * τ.val⁻¹) ≤ δ ∧
          ∀ n < P, Real.exp (warmQuarterThermalNormalization b (v.densityDilation (hρ i)) τ D strength (ρ i) n -
            (δ ^ 2 / 4) * warmQuarterThermalPoissonMean b τ (ρ i) n) ≤ δ := by
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let β := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβ : 0 < β := by dsimp only [β]; exact div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hTemp : Tendsto (fun i ↦ scaledInverseTemperature 1 (τ i)) dilute (𝓝 β) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2.congr
      fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm
  obtain ⟨P, hP, δ, hδ, hδmax, hReturn⟩ := exists_eventually_warmQuarterThermalReturnCutoff τ hβ hErr hTemp
  refine ⟨P, hP, δ, hδ, hδmax, ?_⟩
  filter_upwards [eventually_warmQuarterPoissonNormalization v ρ T hρ hρ₀ (gain := gain) hθ hθ₁ hWarm P hδ]
    with nominal hn
  filter_upwards [hn, hReturn] with i hi hiReturn
  filter_upwards [hi] with box hb
  exact ⟨hb.1, hb.2.1, (warmQuarter_thermalDensity_eq hθ ▸ hiReturn (scaledBox (hρ i) box)), hb.2.2⟩

end
end BoseEinstein

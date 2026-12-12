import BoseEinstein.ExchangeCoarseSeparatedSector
import BoseEinstein.ExchangeNativeRoundedSupportingInputs

/-! # Order the supporting scales and separated exchange witnesses -/

namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

noncomputable section

local notation "colorBound" => ((27 ^ 3 * (27 ^ 3 - 1) + 1 : ℕ) : ℝ)

/-- A separated exchange estimate uniform at a fixed lower inverse
temperature supplies the same native auxiliary for all rounded fields.
The defect constant is fixed before the microscopic width and dilution. -/
theorem exists_eventually_canonicalCoarseExchangeAuxiliary_of_separated
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {sideFactor : ℝ} (hSideFactor : 2 ≤ sideFactor)
    (hExchange : ∀ βstar > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1,
      ∃ uMax > (0 : ℝ), ∀ (i : ℕ) (b : Box),
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let u := w.scatteringLength
        let K := densityDilationHealingLength v (hρ i)
        let β := τ.val⁻¹ / rescaledKineticCoefficient
        let slope := rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy w τ) 1
        let μ := 108 / rescaledKineticCoefficient * u
        ∀ (hK : 1 ≤ K), βstar ≤ β → u ≤ β → u ≤ 1 → u ≤ uMax → u * K ^ 2 = 1 → u * K ^ 3 = K →
        |slope| ≤ 5 * u → slope + u ^ 2 ≤ 108 * u → sideFactor * K < b.side.val →
        (∀ n : ℕ, 0 < interactionPartitionFunction (b.withParticles n) w τ →
          rescaledKineticCoefficient * canonicalFreeEnergy b w τ +
            slope * ((n : ℝ) - b.particles) - u ^ 2 * |(n : ℝ) - b.particles| ≤
          rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles n) w τ) →
        CanonicalSeparatedCoarseExchangeAuxiliary D l₀ b w τ K μ hK) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ := by
  obtain ⟨βstar, hβstar, hScales⟩ :=
    exists_eventually_nativeRoundedSupportingInputs v ρ T hρ hρ₀ hθ hTemp sideFactor
  obtain ⟨D, hD, hSectors⟩ := hExchange βstar hβstar
  refine ⟨colorBound * D, mul_nonneg (by positivity) hD, ?_⟩
  intro l₀ hl₀
  obtain ⟨uMax, huMax, hSectors⟩ := hSectors l₀ hl₀
  filter_upwards [hScales huMax] with i hi
  obtain ⟨hβ, _, huβ, hu₁, huSmall, hK, huK, huK', hSlope, hMu, hBox⟩ := hi
  filter_upwards [hBox] with box hb
  intro b w τ K μ
  obtain ⟨hSide, hSupport⟩ := hb
  have hRoom : 2 * K ≤ b.side.val :=
    (mul_le_mul_of_nonneg_right hSideFactor (zero_le_one.trans hK)).trans hSide.le
  exact canonicalCoarseExchangeAuxiliary_of_separated hK hRoom hD
    (fun j hj ↦ (hSupport j hj).2 (Nat.le_of_lt_succ j.isLt))
    (hSectors i b hK hβ huβ hu₁ huSmall huK huK' hSlope hMu hSide (fun n hn ↦ (hSupport n hn).1))

end
end BoseEinstein

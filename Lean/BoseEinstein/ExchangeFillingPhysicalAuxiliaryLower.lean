import BoseEinstein.ExchangeFillingWarmFockLower
import BoseEinstein.ExchangeFillingActivePhysicalLimit

/-! The sharp lower input of coarse filling in both temperature regimes. -/
namespace BoseEinstein

open Filter
open scoped Topology

open private tendsto_coldIdealDensity from BoseEinstein.CanonicalPhysicalColdLocalLimit

noncomputable section

/-- The actual finite auxiliary outputs supply the sharp-lower premise of
the physical exchange theorem in the warm and cold regimes. -/
theorem exchangeFilling_physicalAuxiliarySharpLower
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (H : ι → SideLength) (K β : ι → ℝ)
    (hβ : ∀ i, 0 < β i)
    (hTemp : (∃ βlim : ℝ, 0 < βlim ∧ Tendsto β l (𝓝 βlim)) ∨ Tendsto β l atTop)
    (hK : Tendsto K l atTop)
    (average : ∀ i, FockSpectralTrial (H i) (v.densityDilation (hρ i)))
    {R : ℝ} (hR : 1 ≤ R) (hEnergy : ∀ᶠ i in l, Summable (average i).weightedSectorEnergy) :
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    let thermal (i : ι) := zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))
    let d (i : ι) := (average i).meanParticles / (H i).val ^ 3
    let f (i : ι) := ((average i).rescaledFreeEnergy (hβ i) / (H i).val ^ 3 +
      idealContinuumLogPressure (β i) / β i) / u i
    (∀ᶠ i in l, K i ≤ (H i).val ∧ (H i).val ≤ R * K i ∧ u i * K i ^ 2 = 1) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ b₀ d₀ : ℝ,
      Tendsto thermal (U : Filter ι) (𝓝 b₀) → Tendsto d (U : Filter ι) (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ i in (U : Filter ι), f i ≤ C) →
      ∀ ε > 0, ∀ᶠ i in (U : Filter ι), localScatteringPolynomial b₀ d₀ - ε ≤ f i := by
  intro u thermal d f hScale
  rcases hTemp with ⟨βlim, hβlim, hWarm⟩ | hCold
  · have hThermal : Tendsto thermal l (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) :=
      (hWarm.rpow_const (.inl hβlim.ne')).const_mul zetaThreeHalves
    exact warm_auxiliaryFock_exchangeFillingLower v ρ hρ hρ₀ H K β thermal hβ hβlim hWarm hThermal
      hK average hR hEnergy hScale
  · exact cold_auxiliaryFock_exchangeFillingLower v ρ hρ hρ₀ H K β thermal hβ hCold
      (tendsto_coldIdealDensity hCold) hK average hR hEnergy hScale

end
end BoseEinstein

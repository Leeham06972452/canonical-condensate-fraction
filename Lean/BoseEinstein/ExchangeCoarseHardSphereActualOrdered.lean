import BoseEinstein.ExchangeCoarseHardSphereOrdered
import BoseEinstein.ExchangeFillingManyChartIdealKineticCoarse

/-! The hard-sphere upper coarse auxiliary from the actual native exchange. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Topology

/-- The actual upper hard-sphere exchange supplies the ordered coarse
auxiliary required by the local pressure and occupation estimates. -/
theorem exists_eventually_hardSphereCoarseExchangeAuxiliary
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := (Interaction.hardSphere a).densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength (.hardSphere a) (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ := by
  refine exists_eventually_hardSphereCoarseExchangeAuxiliary_of_uniformKinetic a ρ T hρ hρ₀ hθ hTemp ?_
  intro βstar hβstar
  let B := zetaThreeHalves * βstar ^ (-(3 / 2 : ℝ)) + 52 / βstar
  have hB : 0 ≤ B := add_nonneg (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβstar.le _))
    (div_nonneg (by norm_num) hβstar.le)
  obtain ⟨D, hD, hCost⟩ := exists_manyChartIdealUpperPureCost_le_coarse zero_le_one hB
  refine ⟨D, hD, ?_⟩
  intro C _ _ _ _ b M a' F s K r hK hr hF hrL hrM hSmall hM w hb β u hβ hu huK hrScale hCap A hA hSub
  exact hCost F s hK hr hF hrL hrM hSmall hM w hb hβ hu huK (by rwa [one_mul]) hCap hA hSub

/-- The rounded physical fields of both signs inherit the actual native
upper auxiliary exchange in the original order of limits. -/
theorem exists_eventually_hardSphere_nativeRoundedFields
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ gain : ℝ,
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (fun b w τ K μ _ S ↦ ColdRoundedWitnessNativeAuxiliary D l₀ gain b w τ K μ S ∧
          WarmRoundedQuarterNativeAuxiliary D l₀ gain b w τ K μ S) := by
  obtain ⟨D, hD, hExchange⟩ := exists_eventually_hardSphereCoarseExchangeAuxiliary a ρ T hρ hρ₀ hθ hTemp
  exact ⟨D, hD, fun l₀ hl₀ gain ↦ eventually_nativeRoundedFields_of_coarseExchange
    (.hardSphere a) ρ T hρ base ζ (hExchange l₀ hl₀) gain⟩

end BoseEinstein


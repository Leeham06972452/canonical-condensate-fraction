import BoseEinstein.ExchangeCoarseBoundedOrdered
import BoseEinstein.ExchangeCoarseHardSphereActualOrdered

/-! The common ordered coarse auxiliary for the two physical interactions. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

/-- The hard-sphere branch uses the actual native exchange. A uniform
one-color bounded exchange then gives the common coarse pressure input. -/
theorem exists_eventually_coarseExchange_of_boundedOneColor
    (hBounded : ∀ R ≥ (1 : ℝ), ∀ βstar > (0 : ℝ),
      ∃ D ≥ (0 : ℝ), BoundedUpperCoarseOneColor R βstar D)
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0)) (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ := by
  have hZero := hρ₀.mono_right nhdsWithin_le_nhds
  cases v with
  | hardSphere a => exact exists_eventually_hardSphereCoarseExchangeAuxiliary a ρ T hρ hZero hθ hTemp
  | bounded a =>
      let R := max 1 (a.range / a.scatteringLength)
      have hR : 1 ≤ R := le_max_left _ _
      have hRange : a.range ≤ R * a.scatteringLength :=
        (div_le_iff₀ a.scatteringLength_pos).mp (le_max_right _ _)
      exact exists_eventually_boundedCoarseExchangeAuxiliary_of_oneColor a ρ T hρ hZero hθ hTemp hR hRange
        (hBounded R hR)

end BoseEinstein

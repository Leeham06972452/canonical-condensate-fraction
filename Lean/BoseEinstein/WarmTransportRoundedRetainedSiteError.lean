import BoseEinstein.WarmTransportRoundedCanonicalDiameter
import BoseEinstein.WarmTransportRoundedRetainedSiteBudget

/-! The warm retained mean with explicit local site error. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The original physical rounded warm retained mean is within any
prescribed tolerance of the ideal fraction, plus the site failure probability. -/
theorem exists_eventually_roundedWarmRetainedSiteBudget
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ η > (0 : ℝ), ∃ limit > (0 : ℝ), ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmRetainedSiteBudgetAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ η limit tolerance :=
  exists_eventually_roundedWarmRetainedSiteBudget_of_diameter v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
    (exists_eventually_roundedWarmDiameterCost v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase) hTolerance

end
end BoseEinstein

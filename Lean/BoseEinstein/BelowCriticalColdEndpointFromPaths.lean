import BoseEinstein.CanonicalPhysicalColdLocalLimit

/-! # Cold physical endpoint comparison from the subperiod path bounds -/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

/-- In the cold regime the ordered canonical local limit supplies the terminal
population estimate. The remaining hypotheses control the site tests and
the diameter loss of the marked paths. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldPathBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    (hPath : BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) :=
  eventually_openCycleEndpointAverage_ge_of_coldLocalLimit_and_pathBounds v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha
    (belowCriticalColdLocalLimit_from_physical v ρ T hρ (hρ₀.mono_right nhdsWithin_le_nhds) hCold) hPath

end BoseEinstein

import BoseEinstein.StandaloneFromPhysicalFieldBounds
import BoseEinstein.WarmTransportRoundedTerminalOverlap

/-! # Main statements from the remaining physical estimates -/

namespace BoseEinstein

open Filter Set
open scoped Topology

/-- In the warm regime, the exact ordered terminal-deletion comparison
on one admissible subdivision of each physical rounded mesh. -/
def BelowCriticalWarmDeletionVariation (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) : Prop :=
  ∃ (base : ℕ) (L : ℕ → ℝ), 1 < base ∧ Tendsto L atTop atTop ∧
    ∀ {massTolerance error : ℝ}, 0 < massTolerance → 0 < error →
      ∃ η ∈ Ioc (0 : ℝ) 1, ∃ limit > (0 : ℝ),
        4 * η ≤ massTolerance / 5 ∧ 6 * limit * (1 + massTolerance / 10) ≤ massTolerance / 5 ∧
        ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
          ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
            RoundedWarmTerminalDeletionVariationAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
              (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
              base (L i) nominal t₀ η limit error

/-- The main theorem and its corollary follow from the cold field bounds
and the warm comparison of the exact terminal deletion laws. -/
theorem standaloneTheorem1_and_corollary2_of_coldSparsePressures_and_warmDeletionVariation
    (hCold : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ (base : ℕ) (ζ : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
        0 ≤ ζ ∧ (base : ℝ) ^ ζ = 2 ∧ BelowCriticalColdSparsePressures v ρ T hρ base ζ)
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmDeletionVariation v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_coldSparsePressures_and_warmRectangles hCold ?_
  intro v ρ T hρ hρ₀ θ hθ hRatio
  obtain ⟨base, L, hbase, hL, hVariation⟩ := hWarm v ρ T hρ hρ₀ θ hθ hRatio
  exact belowCriticalWarmRectangleBounds_of_roundedTerminalDeletionVariation v ρ T hρ
    (hρ₀.mono_right nhdsWithin_le_nhds) hθ.1 hθ.2 hRatio hbase L hL hVariation

end BoseEinstein

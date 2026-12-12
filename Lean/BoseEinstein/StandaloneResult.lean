import BoseEinstein.StandaloneFromSelectedActiveFilling
import BoseEinstein.SelectedQuarterActiveCoarseFilling

/-! The original canonical condensate fraction and its corollary. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

/-- Theorem 1 and Corollary 2 of the standalone manuscript. -/
theorem standaloneTheorem1_and_corollary2 : StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  apply standaloneTheorem1_and_corollary2_of_selectedActiveFilling
  intro base hBase ζ _hζ hζ₁ _hζb v ρ T hρ hρ₀ θ hθ hTemp
  have hρzero := hρ₀.mono_right nhdsWithin_le_nhds
  have hb : θ ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hθ.1 hθ.2 (by norm_num)
  let δ := (1 - θ ^ (3 / 2 : ℝ)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb)
  have hGap : θ ^ (3 / 2 : ℝ) + δ < 1 := by dsimp only [δ]; linarith only [hb]
  obtain ⟨D, hD, hExchange⟩ :=
    exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ hρ₀ θ hθ hTemp
  have hNative : EventuallyNativeCoarseExchange D v ρ T hρ := fun {width} hw hw₁ ↦
    hExchange width ⟨hw, hw₁⟩
  obtain ⟨coarseMin, hMin, hFilling⟩ :=
    exists_eventually_selectedQuarterActiveCoarseFilling v ρ T hρ hρzero hθ hTemp
      (by omega : 0 < base) hζ₁ hδ hGap hD hNative
  exact ⟨coarseMin, hMin, δ, hδ, fun hg ↦ hFilling coarseMin le_rfl ⟨hg.1.le, hg.2⟩⟩

/-- The standalone canonical condensate fraction law. -/
theorem standaloneTheorem1 : StandaloneTheorem1 := standaloneTheorem1_and_corollary2.1

/-- The standalone corollary in the original temperature and density units. -/
theorem standaloneCorollary2 : StandaloneCorollary2 := standaloneTheorem1_and_corollary2.2

end BoseEinstein

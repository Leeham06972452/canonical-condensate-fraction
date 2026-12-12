import BoseEinstein.ExchangeCoarseHardSphereActualOrdered
import BoseEinstein.ColdNativeOrderedPressureFromAuxiliary
import BoseEinstein.WarmSparsePressureFromNativeAuxiliary
import BoseEinstein.WarmQuarterUniformOccupancy

/-! The actual hard-sphere attractive pressure and warm coarse occupation in the original limits. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

/-- The actual hard-sphere exchange supplies the ordered enlarged attractive
pressure both at zero and at a positive subcritical reduced temperature. -/
theorem exists_ordered_hardSphereNativeUpperSparsePressureBound
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) :
    ∃ gain > (0 : ℝ), ∃ mass ≥ (0 : ℝ),
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (fun b v τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b v τ S gain μ mass) := by
  obtain ⟨D, hD, hActual⟩ :=
    exists_eventually_hardSphere_nativeRoundedFields a ρ T hρ hρ₀ hθ hTemp base ζ
  have hPressure :
      ∃ l₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧
        (EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) →
          EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
            (fun b v τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b v τ S gain μ mass)) := by
    by_cases hZero : θ = 0
    · subst θ
      exact exists_ordered_coldNativeUpperSparsePressureBound_of_auxiliary (.hardSphere a) ρ T hρ hρ₀ hTemp hBase hζ hζ₁ hD
    · exact exists_ordered_warmNativeUpperSparsePressureBound_of_auxiliary (.hardSphere a) ρ T hρ hρ₀
        (lt_of_le_of_ne hθ.1 (Ne.symm hZero)) hθ.2 hTemp hBase hζ hζ₁ hD
  obtain ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, hPressure⟩ := hPressure
  refine ⟨gain, hGain, mass, hMass, hPressure ?_⟩
  exact (hActual l₀ ⟨hl₀, hl₁.le⟩ gain).mono (fun _ _ _ _ _ {_} _ h ↦ h.1)

/-- The actual warm hard-sphere upper coarse occupation holds for every
nonnegative quarter gain with a single mass constant. -/
theorem exists_eventually_hardSphereWarmQuarterUniformCoarseOccupancy
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) :
    ∃ mass ≥ (0 : ℝ), ∀ gain : ℝ, 0 ≤ gain →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) := by
  obtain ⟨D, hD, hActual⟩ :=
    exists_eventually_hardSphere_nativeRoundedFields a ρ T hρ hρ₀ ⟨hθ.1.le, hθ.2⟩ hTemp base ζ
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hCount⟩ :=
    exists_eventually_roundedWarmQuarterUniformCoarseOccupancy_of_nativeAuxiliary (.hardSphere a) ρ T hρ hρ₀
      hθ.1 hθ.2 hTemp base ζ hD
  refine ⟨mass, hMass, fun gain hGain ↦ hCount gain hGain ?_⟩
  exact (hActual l₀ ⟨hl₀, hl₁.le⟩ gain).mono (fun _ _ _ _ _ {_} _ h ↦ h.2)

end BoseEinstein



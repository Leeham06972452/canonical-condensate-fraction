import BoseEinstein.WarmQuarterOrderedNativePressure
import BoseEinstein.WarmQuarterUniformOccupancy

/-! The pressure and the occupation tail on a common rounded witness. -/
namespace BoseEinstein

open Filter Set OAI.HardSphere
open scoped Topology

noncomputable section

/-- The physical pressure deficit and long occupation lower tail share the
same gain, arm, and retained quota throughout all three warm limits. -/
theorem exists_eventually_roundedWarmQuarterPressureAndLongOccupationTail_of_occupancyAndRetained
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm quota mass : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hQuota : 0 < quota) (hMass : 0 ≤ mass)
    (hOccupancy : EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass))
    (hRetained : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S)) :
    ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦
        WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
        WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  obtain ⟨energy, hEnergy, hCoarse⟩ :=
    exists_eventually_roundedWarmQuarterCoarseBathInputs_of_occupancy v ρ T hρ hρ₀ hθ hWarm
      hBase hζ.le hGain.le hOccupancy
  have hPressure := eventually_roundedWarmQuarterNegativePressure_of_retainedAndThermalBath
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain hArm hQuota hRetained (fun P tolerance hTolerance ↦ by
      obtain ⟨C, _, hLinear⟩ := exists_eventually_roundedWarmQuarterLinearBath_of_coarse v ρ T hρ hρ₀
        hθ hθ₁ hWarm hBase ζ hGain.le hMass hEnergy hCoarse P
      exact eventually_roundedWarmQuarterWeightedBathBudget_of_linear v ρ T hρ hρ₀ base ζ gain P hTolerance
        (C := C) hLinear)
  obtain ⟨rate, hRate, hTail⟩ := exists_eventually_roundedWarmQuarterLongOccupationTail_of_pressure
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi (half_pos hQuota) hPressure
  refine ⟨rate, hRate, ?_⟩
  unfold EventuallyColdRoundedWitnesses at hPressure hTail ⊢
  filter_upwards [hPressure, hTail] with nominal hnPressure hnTail
  filter_upwards [hnPressure, hnTail] with i hiPressure hiTail
  filter_upwards [hiPressure, hiTail] with box hbPressure hbTail
  intro b w τ K mesh m r n L V hV hValid
  exact ⟨hbPressure mesh V hV hValid, hbTail mesh V hV hValid⟩

/-- The native auxiliary scale is chosen first. Every later valid choice of
gain and arm can use it for both exact physical warm conclusions. -/
theorem exists_eventually_roundedWarmQuarterPressureAndLongOccupationTail_of_nativeAuxiliaryAndRetained
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ} (hζ : ζ < 1) (hD : 0 ≤ D) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      ∀ gain arm quota : ℝ, 0 < gain → 0 < arm → arm ≤ 2 → 0 < quota →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain) →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S) →
        ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ _ _ S ↦
            WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
            WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hOccupancy⟩ :=
    exists_eventually_roundedWarmQuarterUniformCoarseOccupancy_of_nativeAuxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm
      base ζ hD
  refine ⟨l₀, hl₀, hl₁, fun gain arm quota hGain hArm hArmHi hQuota hAux hRetained ↦ ?_⟩
  exact exists_eventually_roundedWarmQuarterPressureAndLongOccupationTail_of_occupancyAndRetained
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi hQuota hMass
    (hOccupancy gain hGain.le hAux) hRetained

end
end BoseEinstein

import BoseEinstein.WarmBoundedOrderedLongSupplyParameters
import BoseEinstein.WarmBoundedOrderedRelativeLower
import BoseEinstein.WarmQuarterPhysicalPressureAndTail

/-! Bounded repulsion gives both physical warm bounds on the original probes. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- Fix the auxiliary scale, gain, and odd arm before testing the native
bounded coarse filling, relative occupancy, and auxiliary estimates. -/
theorem exists_eventually_warmBoundedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ Daux δ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
      ∃ rate > 0, EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  let R₀ := confinementRange (.bounded a) / a.scatteringLength
  have hR₀ : 0 ≤ R₀ := div_nonneg (confinementRange_pos (.bounded a)).le a.scatteringLength_pos.le
  have hδ' : 0 < δ / 6 := by positivity
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hOccupancy⟩ :=
    exists_eventually_roundedWarmQuarterUniformCoarseOccupancy_of_nativeAuxiliary (.bounded a)
      ρ T hρ hρ₀ hθ hθ₁ hWarm base ζ hDaux
  obtain ⟨A, hA, hRA, hData⟩ := exists_eventually_warmBoundedRetainedData_of_occupancyAndLowerWithCap
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hBase R₀ hζ.le hMass
  obtain ⟨D, hD, hLower⟩ := exists_eventually_warmBoundedRetainedLowerWithCap_of_coarseOccupancy
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hBase (ζ := ζ) hδ hA
  obtain ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, hLong⟩ :=
    exists_eventually_warmBoundedLongSupply_parameters a ρ T hρ hρ₀ hθ hWarm hBase hζ hδ' hA hD hClearance
      hR₀ le_rfl hRA M
  refine ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota, fun hAux hCoarse ↦ ?_⟩
  have hOcc := hOccupancy gain hGain.le hAux
  exact exists_eventually_roundedWarmQuarterPressureAndLongOccupationTail_of_occupancyAndRetained
    (.bounded a) ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi hQuota hMass hOcc
    (hLong (hData gain arm (δ / 6) D clearance M hGain.le hGainHi hOcc
      (hLower M hGain.le hArm hArmHi hRange hCoarse)))

end
end BoseEinstein

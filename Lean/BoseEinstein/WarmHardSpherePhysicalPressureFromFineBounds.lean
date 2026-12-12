import BoseEinstein.WarmHardSphereCoarseFromFineBudgets
import BoseEinstein.WarmHardSpherePhysicalPressureAndTail

/-! The warm hard-sphere pressure and tail consume the native exchange
inputs and the actual coarse and fine counts of their active sectors. -/

namespace BoseEinstein

open Filter Set OAI.HardSphere
open scoped Topology

noncomputable section

/-- Choose all retention and pressure parameters before the ordered
limits. The comparison auxiliary and native active-state counts supply
the negative quarter pressure and long occupation lower tail. -/
theorem exists_eventually_warmHardSphereQuarterPressureAndTail_of_nativeAuxiliaryAndFineBounds
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ Daux δ clearance r₀ : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (hr₀ : 0 < r₀) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      ∃ rate > 0, EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  obtain ⟨M, hCounts⟩ := exists_eventually_warmHardSphereCoarseFillAndOccupancy_of_activeFineBounds
    a ρ T hρ hρ₀ hθ hθ₁ hWarm (base := base) (ζ := ζ) (clearance := clearance) hδ hr₀
  obtain ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota, hBound⟩ :=
    exists_eventually_warmHardSphereQuarterPressureAndTail_of_nativeAuxiliaryAndLower
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hDaux hδ hClearance M
  exact ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota,
    fun hAux hFine ↦ hBound hAux (hCounts hGain.le hFine)⟩

end
end BoseEinstein

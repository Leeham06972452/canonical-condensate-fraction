import BoseEinstein.WarmQuarterPhysicalReplantEndpoint
import BoseEinstein.WarmBoundedCoarseFromFineBudgets

/-! Native fine multiple counts are sufficient for the warm relative occupancy. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

noncomputable section

/-- Coarse filling and the two fine multiple-count tests under the actual
maximizing quarter-field law. -/
def WarmRoundedQuarterFineCountsAndFilling (r₀ W gain δ thermal clearance : ℝ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere a => WarmRoundedHardSphereFineCountsAndFilling r₀ W gain δ thermal clearance b (.hardSphere a) T K μ S
  | .bounded a => WarmRoundedBoundedFineCountsAndFilling r₀ W gain δ thermal clearance b (.bounded a) T K μ S

/-- The common relative occupancy cap is fixed before the gain and arm. -/
theorem exists_eventually_warmQuarterCoarseFillAndOccupancy_of_activeFineBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} {ζ δ r₀ clearance : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ {gain : ℝ}, 0 ≤ gain →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) := by
  cases v with
  | hardSphere a =>
    exact exists_eventually_warmHardSphereCoarseFillAndOccupancy_of_activeFineBounds
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hδ hr₀
  | bounded a =>
    exact exists_eventually_warmBoundedCoarseFillAndOccupancy_of_activeFineBounds
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hδ hr₀

/-- With the native auxiliary and physical fine-count inputs, both
warm estimates hold on the original quarter probes in the native order. -/
theorem exists_eventually_warmQuarterPressureAndTail_of_nativeAuxiliaryAndFineCounts
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ Daux δ r₀ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hClearance : 0 < clearance) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  obtain ⟨M, hCoarse⟩ := exists_eventually_warmQuarterCoarseFillAndOccupancy_of_activeFineBounds
    v ρ T hρ hρ₀ hθ hθ₁ hWarm (base := base) (ζ := ζ) (clearance := clearance) hδ hr₀
  obtain ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota, hFinal⟩ :=
    exists_eventually_warmQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
      v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hDaux hδ hClearance M
  exact ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota,
    fun hAux hFine ↦ hFinal hAux (hCoarse hGain.le hFine)⟩

end
end BoseEinstein

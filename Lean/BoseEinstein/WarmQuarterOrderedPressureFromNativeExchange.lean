import BoseEinstein.WarmQuarterOrderedFineCountsFromNativeExchange

/-! Warm pressure and occupation tails from the native exchange and active coarse filling. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The same native exchange input supplies weighted occupancy and both
fine multiple-count bounds for the original quarter probes. -/
theorem exists_eventually_warmQuarterPressureAndTail_of_canonicalExchangeAndActiveFilling
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterActiveCoarseFilling (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) →
      ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  obtain ⟨r₀, hr₀, clearance, hClearance, hFine⟩ :=
    exists_eventually_warmQuarterFineCountsAndFilling_of_canonicalExchange
      v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ.le hδ hD hExchange
  obtain ⟨width, gain, arm, quota, hWidth, hWidth₁, hGain, hGain₁, hArm, hArm₂, hQuota, hPressure⟩ :=
    exists_eventually_warmQuarterPressureAndTail_of_nativeAuxiliaryAndFineCounts
      v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hD hδ hr₀ hClearance
  have hAux := (eventually_nativeRoundedFields_of_coarseExchange
    v ρ T hρ base ζ (hExchange hWidth hWidth₁.le) gain).mono (fun _ _ _ _ _ _ _ h ↦ h.2)
  exact ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hQuota,
    fun hFill ↦ hPressure hAux (hFine ⟨hGain.le, hGain₁⟩ hFill)⟩

end
end BoseEinstein

import BoseEinstein.WarmSelectedQuarterPhysicalPressure
import BoseEinstein.WarmTransportRoundedCrossedTerminalMiddle
import BoseEinstein.WarmRoundedMarkNativeAuxiliary

/-! Ordered deletion on the coarse scale chosen for the warm pressure. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

/-- The same large coarse scale can be used for the repulsive quarter
pressure, the upper site tests and the exact two-terminal comparison. -/
theorem belowCriticalWarmDeletionVariation_of_selectedActiveFilling
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor)
    (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ D δ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hD : 0 ≤ D) (hδ : 0 < δ) (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ)
    (hFilling : ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)))) :
    BelowCriticalWarmDeletionVariation v ρ T hρ := by
  have hb₀ : 0 < base := by omega
  have hCoarse : 4 ≤ 4 * (coarseFactor : ℝ) := by
    have hFactor : (1 : ℝ) ≤ coarseFactor := by exact_mod_cast hCoarseFactor
    linarith only [hFactor]
  obtain ⟨gain, arm, quota, hGain, hGain₁, _, _, hQuota, hPressure⟩ :=
    exists_eventually_warmSelectedQuarterPressureAndTail_of_canonicalExchangeAndActiveFilling
      v ρ T hρ hρ₀ hθ.1 hθ.2 hWarm hCoarseFactor hb₀ hζ₁ hδ hD hExchange
  obtain ⟨_, _, hFields⟩ := hPressure (hFilling ⟨hGain, hGain₁⟩)
  let margin := quota / 2
  have hMargin : 0 < margin := half_pos hQuota
  have hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin gain b w τ S)
      (4 * (coarseFactor : ℝ)) := by
    unfold EventuallyWarmRoundedWitnesses at hFields
    unfold EventuallyColdRoundedWitnesses
    filter_upwards [hFields] with nominal hNominal
    filter_upwards [hNominal] with i hi
    filter_upwards [hi] with box hBox
    intro b w τ K mesh m r n L V hV hValid
    exact warmRoundedNegativeQuarterBound_of_closedPressure b w τ (mesh.siteCount_pos hb₀)
      (subperiodWitnessSites V hValid) (θ ^ (3 / 2 : ℝ)) margin gain (hBox mesh V hV hValid).1
  let unmarked := min 1 (margin / 256)
  have hu : unmarked ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hAttractive : ∀ {l₀ strength : ℝ}, 0 < l₀ → l₀ < 1 → 0 < strength →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ strength)
        (4 * (coarseFactor : ℝ)) := by
    intro l₀ strength hl₀ hl₁ _
    exact (eventually_nativeRoundedFields_of_coarseExchange v ρ T hρ base ζ
      (hExchange hl₀ hl₁.le) strength (4 * (coarseFactor : ℝ))).mono (fun _ _ _ _ _ _ _ h ↦ h.1)
  exact belowCriticalWarmDeletionVariation_of_crossedMeshComparisonAtScale v ρ T hρ hρ₀ hθ.1 hθ.2 hWarm
    hBase hContract hζ hζ₁ hζb hD hMargin hGain hu (min_le_right _ _) hCoarse hQuarter hAttractive
    (roundedWarmCrossedTerminalMeshComparison base (by omega) hBase hContract (4 * (coarseFactor : ℝ)))

end BoseEinstein

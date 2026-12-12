import BoseEinstein.StandaloneFromOrderedColdFields
import BoseEinstein.WarmTransportOrderedDeletionVariation
import BoseEinstein.WarmQuarterPhysicalReplantFromFineCounts
import BoseEinstein.WarmRoundedMarkNativeAuxiliary

/-! # The remaining native exchange and quarter-cell inputs -/

namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

set_option maxHeartbeats 2000000 in
/-- The native quarter-cell replant bound supplies the actual mark
shortage input to warm deletion, with the same probe and field scale.
The marking fraction is chosen after the pressure gain and margin. -/
theorem belowCriticalWarmDeletionVariation_of_nativeRoundedFields
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    {D Daux δ r₀ clearance : ℝ} (hD : 0 ≤ D) (hDaux : 0 ≤ Daux)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hClearance : 0 < clearance)
    (hAttractive : ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → 0 < gain →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain))
    (hQuarterAux : ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → gain ∈ Ioc (0 : ℝ) 1 →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain))
    (hFine : ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance))
    (hCompare : RoundedWarmCrossedTerminalMeshComparison base (by omega)) :
    BelowCriticalWarmDeletionVariation v ρ T hρ := by
  have hb₀ : 0 < base := by omega
  obtain ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGain₁, _, _, hQuota, hReplant⟩ :=
    exists_eventually_warmQuarterPressureAndTail_of_nativeAuxiliaryAndFineCounts
      v ρ T hρ hρ₀ hθ.1 hθ.2 hWarm hb₀ (ζ := ζ) hζ₁ hDaux hδ hr₀ hClearance
  obtain ⟨rate, _, hPressure⟩ := hReplant (hQuarterAux hl₀ hl₁ ⟨hGain, hGain₁⟩) (hFine ⟨hGain, hGain₁⟩)
  let margin := quota / 2
  have hMargin : 0 < margin := half_pos hQuota
  have hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin gain b w τ S) := by
    unfold EventuallyColdRoundedWitnesses at hPressure ⊢
    filter_upwards [hPressure] with nominal hNominal
    filter_upwards [hNominal] with i hi
    filter_upwards [hi] with box hBox
    intro b w τ K mesh m r n L V hV hValid
    exact warmRoundedNegativeQuarterBound_of_closedPressure b w τ (mesh.siteCount_pos hb₀)
      (subperiodWitnessSites V hValid) (θ ^ (3 / 2 : ℝ)) margin gain (hBox mesh V hV hValid).1
  let unmarked := min 1 (margin / 256)
  have hu : unmarked ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  exact belowCriticalWarmDeletionVariation_of_crossedMeshComparison v ρ T hρ hρ₀ hθ.1 hθ.2 hWarm
    hBase hContract hζ hζ₁ hζb hD hMargin hGain hu (min_le_right _ _) hQuarter hAttractive hCompare

set_option maxHeartbeats 2600000 in
/-- The exact manuscript statements from the common attractive exchange,
the two repulsive quarter-cell estimates, and the fixed-mesh deletion
comparison. The same routing base serves both temperature regimes. -/
theorem standaloneTheorem1_and_corollary2_of_nativeRoundedFields
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hζb : (base : ℝ) ^ ζ = 2)
    (hAttractive : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ico (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ D ≥ (0 : ℝ), ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → 0 < gain →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain))
    (hColdQuarter : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ ε > 0, ∃ density > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S ε μ density))
    (hWarmQuarterAux : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ D ≥ (0 : ℝ), ∀ {l₀ gain : ℝ}, 0 < l₀ → l₀ < 1 → gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain))
    (hWarmFine : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ δ > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ clearance > (0 : ℝ), ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (WarmRoundedQuarterFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance))
    (hCompare : RoundedWarmCrossedTerminalMeshComparison base (by omega)) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_orderedColdFields_and_warmDeletionVariation
    hBase hContract hζ hζb ?_ hColdQuarter ?_
  · intro v ρ T hρ hρ₀ hCold
    obtain ⟨D, hD, hAux⟩ := hAttractive v ρ T hρ hρ₀ 0 ⟨le_rfl, zero_lt_one⟩ hCold
    obtain ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, hPressure⟩ :=
      exists_ordered_coldNativeUpperSparsePressureBound_of_auxiliary v ρ T hρ
        (hρ₀.mono_right nhdsWithin_le_nhds) hCold (by omega : 0 < base) hζ hζ₁ hD
    exact ⟨gain, hGain, mass, hMass, hPressure (hAux hl₀ hl₁ hGain)⟩
  · intro v ρ T hρ hρ₀ θ hθ hWarm
    obtain ⟨D, hD, hAux⟩ := hAttractive v ρ T hρ hρ₀ θ ⟨hθ.1.le, hθ.2⟩ hWarm
    obtain ⟨Daux, hDaux, hQuarter⟩ := hWarmQuarterAux v ρ T hρ hρ₀ θ hθ hWarm
    obtain ⟨δ, hδ, r₀, hr₀, clearance, hClearance, hFine⟩ := hWarmFine v ρ T hρ hρ₀ θ hθ hWarm
    exact belowCriticalWarmDeletionVariation_of_nativeRoundedFields v ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hθ hWarm hBase hContract hζ hζ₁ hζb hD hDaux
      hδ hr₀ hClearance hAux hQuarter hFine hCompare

end BoseEinstein

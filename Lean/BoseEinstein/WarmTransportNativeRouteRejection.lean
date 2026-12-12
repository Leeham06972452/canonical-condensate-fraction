import BoseEinstein.WarmTransportOrderedRouteRejection
import BoseEinstein.WarmRoundedEscapePressure
import BoseEinstein.WarmTransportRoundedObservedAtRates
import BoseEinstein.WarmTransportRoundedReservedAllowance

/-! The shared native auxiliary witness supplies all but the repulsive
quarter pressure needed for physical warm route rejection. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 2200000 in
/-- The native auxiliary bound supplies the physical upper tests and the
attractive sparse cut. Together with the repulsive quarter pressure it
gives a small discarded mass for the exact rounded warm route sampler. -/
theorem exists_eventually_roundedWarmRouteRejectionBound_of_nativeAuxiliaryAtScale
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance) (hD : 0 ≤ D)
    (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    {coarseMultiplier : ℝ} (hCoarse : 4 ≤ coarseMultiplier)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S) coarseMultiplier) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        ∀ {η limit : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 0 < limit →
        ∀ᶠ t₀ : ℝ in 𝓝[>] 0, ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
          RoundedWarmRouteRejectionBoundAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i)) (by omega : 4 ≤ base)
            (densityDilationHealingLength v (hρ i)) nominal t₀ unmarked η limit tolerance hη coarseMultiplier) := by
  obtain ⟨p, hp, hp₁, tMax, htMax, hRejection⟩ :=
    exists_eventually_roundedWarmRouteRejectionBound_of_coarseMultiplier v ρ T hρ hρ₀ hθ hWarm
      hb hContract hζ hζb hTol coarseMultiplier hCoarse
  have hb₀ : 0 < base := by omega
  obtain ⟨l₀, gain, mass, cut, hl₀, hl₁, hGain, hMass, hCut, hOrdered⟩ :=
    exists_ordered_warmSparseCutBound_and_allUpperTests_of_nativeAuxiliary v ρ T hρ hρ₀ hθ hθ₁ hWarm
      hb₀ hζ hζ₁ hD hp hp₁ coarseMultiplier
  refine ⟨l₀, gain, hl₀, hl₁, hGain, ?_⟩
  intro hAux η limit hη hLimit
  have hTests := hOrdered hAux
  have hSplit : EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ μ _ S ↦
      WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S ∧ WarmRoundedRouteUpperTests p b w τ S) coarseMultiplier := hTests
  have hSparse : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedWitnessSparseCutBound gain mass cut b w τ μ S) coarseMultiplier := by
    unfold EventuallyColdRoundedWitnesses at hSplit ⊢
    filter_upwards [hSplit] with nominal hn
    filter_upwards [hn] with i hi
    filter_upwards [hi] with box hb
    intro b w τ K μ mesh m r n L V hV hValid
    exact (hb mesh V hV hValid).1
  have hUpper : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedRouteUpperTests p b w τ S) coarseMultiplier := by
    unfold EventuallyColdRoundedWitnesses at hSplit ⊢
    filter_upwards [hSplit] with nominal hn
    filter_upwards [hn] with i hi
    filter_upwards [hi] with box hb
    intro b w τ K mesh m r n L V hV hValid
    exact (hb mesh V hV hValid).2
  have hShort := eventually_warmRoundedCanonicalMarkShortage_of_shiftedCut v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hb₀ hζ₁ hMass hCut hMargin hStrength hu.1 hu.2 huMargin η hη hp hSparse hQuarter
  have hClock : Tendsto (fun t : ℝ ↦ t * rescaledKineticCoefficient) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hId : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [id_eq, zero_mul] using hId.mul_const rescaledKineticCoefficient
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos ht rescaledKineticCoefficient_pos
  have hTMax : ∀ᶠ t : ℝ in 𝓝[>] 0, t < tMax := nhdsWithin_le_nhds (Iio_mem_nhds htMax)
  filter_upwards [hClock.eventually hShort, hTMax, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t₀ hShort htMax ht₀
  exact hRejection ⟨ht₀, htMax⟩ hu hη hLimit hUpper hShort

set_option maxHeartbeats 1400000 in
/-- On the same rounded law, the sampler rejection, observed terminal
marginal errors, and allowance for the reserved mark all meet the stated
budget. The marking and selection rates may be fixed before the clock. -/
theorem exists_eventually_roundedWarmRouteAndObservedBudgets_of_nativeAuxiliaryAtScale
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance) (hD : 0 ≤ D)
    (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    {coarseMultiplier : ℝ} (hCoarse : 4 ≤ coarseMultiplier)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S) coarseMultiplier) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        ∀ {η limit : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 12 * η ≤ tolerance / 4 →
        0 < limit → 6 * limit * (1 + tolerance / 24) ≤ tolerance / 4 →
        ∀ᶠ t₀ : ℝ in 𝓝[>] 0, ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
          let b := scaledBox (hρ i) box
          let w := v.densityDilation (hρ i)
          let τ := densityDilationTemperature (hρ i) (T i)
          let β := scaledInverseTemperature (ρ i) (T i)
          RoundedWarmRouteRejectionBoundAt b w τ β (by omega : 4 ≤ base) (densityDilationHealingLength v (hρ i))
            nominal t₀ unmarked η limit tolerance hη coarseMultiplier ∧
          RoundedWarmObservedDensityBoundAt b w τ β base nominal t₀ η limit (fun _ _ _ _ ↦ tolerance) ∧
          RoundedWarmReservedAllowanceAt b β base nominal t₀ η tolerance) := by
  obtain ⟨l₀, gain, hl₀, hl₁, hGain, hRoute⟩ :=
    exists_eventually_roundedWarmRouteRejectionBound_of_nativeAuxiliaryAtScale v ρ T hρ hρ₀ hθ hθ₁ hWarm
      hb hContract hζ hζ₁ hζb hTol hD hMargin hStrength hu huMargin hCoarse hQuarter
  refine ⟨l₀, gain, hl₀, hl₁, hGain, ?_⟩
  intro hAux η limit hη hMark hLimit hSelection
  obtain ⟨tMax, htMax, hObserved⟩ := exists_eventually_roundedWarmObservedDensityConcentration_atRates
    v ρ T hρ hρ₀ hθ hθ₁ hWarm (by omega : 1 < base) hTol ⟨hη.1, hη.2.trans (by norm_num)⟩
    hMark hLimit hSelection
  have hTMax : ∀ᶠ t : ℝ in 𝓝[>] 0, t < tMax := nhdsWithin_le_nhds (Iio_mem_nhds htMax)
  filter_upwards [hRoute hAux hη hLimit, hTMax, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t₀ hR htMax ht₀
  have hO := hObserved t₀ ⟨ht₀, htMax⟩
  have hA := eventually_one_div_roundedWarmTerminalNormalization_le ρ T hρ hθ hWarm (by omega : 0 < base)
    hη.1 ht₀ hTol
  filter_upwards [hR, hO, hA] with nominal hR hO hA
  filter_upwards [hR, hO, hA] with i hR hO hA
  filter_upwards [hR, hO, hA] with box hR hO hA
  exact ⟨hR, hO, hA⟩

/-- The same bound at the reference coarse scale of four healing lengths. -/
theorem exists_eventually_roundedWarmRouteRejectionBound_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance) (hD : 0 ≤ D)
    (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S)) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) →
        ∀ {η limit : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 0 < limit →
        ∀ᶠ t₀ : ℝ in 𝓝[>] 0, ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
          RoundedWarmRouteRejectionBoundAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i)) (by omega : 4 ≤ base)
            (densityDilationHealingLength v (hρ i)) nominal t₀ unmarked η limit tolerance hη) :=
  exists_eventually_roundedWarmRouteRejectionBound_of_nativeAuxiliaryAtScale v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hb hContract hζ hζ₁ hζb hTol hD hMargin hStrength hu huMargin le_rfl hQuarter

/-- The same bound at the reference coarse scale of four healing lengths. -/
theorem exists_eventually_roundedWarmRouteAndObservedBudgets_of_nativeAuxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance D margin strength unmarked : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance) (hD : 0 ≤ D)
    (hMargin : 0 < margin) (hStrength : 0 < strength) (hu : unmarked ∈ Ioc (0 : ℝ) 1)
    (huMargin : unmarked ≤ margin / 256)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedNegativeQuarterBound (θ ^ (3 / 2 : ℝ)) margin strength b w τ S)) :
    ∃ l₀ gain : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) →
        ∀ {η limit : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 12 * η ≤ tolerance / 4 →
        0 < limit → 6 * limit * (1 + tolerance / 24) ≤ tolerance / 4 →
        ∀ᶠ t₀ : ℝ in 𝓝[>] 0, ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
          let b := scaledBox (hρ i) box
          let w := v.densityDilation (hρ i)
          let τ := densityDilationTemperature (hρ i) (T i)
          let β := scaledInverseTemperature (ρ i) (T i)
          RoundedWarmRouteRejectionBoundAt b w τ β (by omega : 4 ≤ base) (densityDilationHealingLength v (hρ i))
            nominal t₀ unmarked η limit tolerance hη ∧
          RoundedWarmObservedDensityBoundAt b w τ β base nominal t₀ η limit (fun _ _ _ _ ↦ tolerance) ∧
          RoundedWarmReservedAllowanceAt b β base nominal t₀ η tolerance) :=
  exists_eventually_roundedWarmRouteAndObservedBudgets_of_nativeAuxiliaryAtScale v ρ T hρ hρ₀ hθ hθ₁ hWarm
    hb hContract hζ hζ₁ hζb hTol hD hMargin hStrength hu huMargin le_rfl hQuarter

end
end BoseEinstein

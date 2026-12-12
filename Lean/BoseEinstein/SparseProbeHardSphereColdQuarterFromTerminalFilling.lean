import BoseEinstein.SparseProbeHardSphereColdQuarterFromFilling
import BoseEinstein.SparseProbeBoundedColdQuarterCoarseReadout
import BoseEinstein.WarmSelectedQuarterFineCounts
import BoseEinstein.ColdNativeHealingClockCases

/-! # The original terminal filling in the hard-sphere cold reduction -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The original active terminal occupation is the physical source mass
for the fine occupancy tests at the same maximizing sector. -/
theorem hardSphereColdQuarterRoundedFillFine_of_terminalCounts
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m))
    {A₀ W ε δ r₀ clearance : ℝ} (hA₀ : 4 ≤ A₀) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hZ : 0 < interactionPartitionFunction full v T)
    (hFill : WarmSelectedQuarterActiveCoarseFilling A₀ W ε (2 * δ) 0 full v T K μ S)
    (hFine : WarmSelectedQuarterFineCountsAndFilling r₀ A₀ W ε δ 0 clearance full v T K μ S) :
    HardSphereColdQuarterRoundedFillFine A₀ W ε δ r₀ clearance full v T K μ S := by
  intro n fiber coarse sites hCoarse H hHlo hHhi hSites hHome hSep w
  have hH : 4 * K ≤ H := (mul_le_mul_of_nonneg_right hA₀ hK).trans hHlo
  obtain ⟨j, hActive⟩ := exists_staticFieldActiveSector full v T w (-1) μ
  let B := full.withParticles j
  have hZB : 0 < interactionPartitionFunction B v T :=
    wholePeriod_partition_pos_withParticles_le full v T hZ (Nat.le_of_lt_succ j.isLt)
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side m) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  refine ⟨j, hActive, ?_, (hFine coarse sites hCoarse hH hHlo hHhi hSites hHome hSep j hActive).2⟩
  have hRead := ofReal_integral_canonicalTerminalCount_tilted_eq_cutMass B v T hZB hw hwAbs
    (measurableSet_exchangeCoarseMeshRegion B.side coarse)
  have hRegion : exchangeCoarseMeshRegion B.side coarse = ⋃ i : coarse, torusMeshCell full.side i.val := by
    ext x
    simp only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop, Subtype.exists]
    rfl
  rw [← hRegion, ← hRead]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [zero_add, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      hFill coarse sites hCoarse hH hHlo hHhi hSites hHome hSep j hActive)

set_option maxHeartbeats 4700000 in
/-- For a cold hard-sphere sequence whose normalized healing clock stays
above a positive constant, the selected quarter-field pressure and active
density follow from the original terminal coarse filling alone. The native
upper exchange supplies the wide cap and both fine occupancy estimates. -/
theorem exists_ordered_hardSphereColdQuarter_pressure_of_terminalFilling
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {clockLower : ℝ} (hClockLower : 0 < clockLower)
    (hClock : ∀ᶠ i in atTop, clockLower ≤
      ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∃ εMax > (0 : ℝ), ∃ density > (0 : ℝ),
    ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
        (4 * ((coarseFactor * base : ℕ) : ℝ)) ε (2 * δ) 0) →
    EventuallyColdSelectedRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (fun full v τ _ μ m S ↦
        let r := torusMeshWidth full.side m
        let inner := coldProbeHalfRegion full.side S (torusMeshCenter full.side) (r / 4)
        sparseProbeQuarterActiveDensity full v τ S ε μ density ∧
        (ε * density / 64) * (S.card : ℝ) * r ≤
          -canonicalStaticFieldPressure full v τ (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / r ^ 2))) := by
  let v := Interaction.hardSphere a
  have hρzero := hρ₀.mono_right nhdsWithin_le_nhds
  obtain ⟨D, hD, hExchange⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ
    hρ₀ 0 ⟨le_rfl, zero_lt_one⟩ hCold
  have hExchange' : EventuallyNativeCoarseExchange D v ρ T hρ :=
    fun hw hw₁ ↦ hExchange _ ⟨hw, hw₁⟩
  obtain ⟨r₀, hr₀, clearance, hClear, hFineCounts⟩ :=
    exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange_of_reducedTemperatureLimit
      v ρ T hρ hρzero (θ := 0) le_rfl zero_lt_one hCold coarseFactor hBase hζ.le hδ hD hExchange'
  let armLimit := clockLower * rescaledKineticCoefficient / 4
  have hArmLimit : 0 < armLimit := by dsimp only [armLimit]; positivity [rescaledKineticCoefficient_pos]
  obtain ⟨arm, hArm, εRaw, hεRaw, density, hDensity, hPressure⟩ :=
    exists_ordered_hardSphereColdQuarter_pressure_of_fillFine a ρ T hρ hρ₀ hCold
      hCoarseFactor hBase hζ hδ hr₀ hClear hArmLimit
  refine ⟨min εRaw 1, lt_min hεRaw one_pos, density, hDensity, ?_⟩
  intro ε hε hSmall hInput
  let A₀ := 4 * (coarseFactor : ℝ)
  let W := 4 * ((coarseFactor * base : ℕ) : ℝ)
  have hA₀ : 4 ≤ A₀ := by
    have h : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hCoarseFactor
    dsimp only [A₀]
    linarith only [h]
  have hInput' : EventuallyColdSelectedRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling A₀ W ε δ (0 ^ (3 / 2 : ℝ))) := by
    apply EventuallyWarmRoundedWitnesses.mono hInput
    intro b w τ K μ m S hFill n fiber coarse sites hC H hH hHlo hHhi hSites hHome hSep j field B η hActive
    have h := hFill coarse sites hC hH hHlo hHhi hSites hHome hSep j hActive
    have hV : 0 ≤ (coarse.card : ℝ) * H ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg b.side.property.le (Nat.cast_nonneg n)) _)
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ hV
    rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    linarith only [hδ]
  have hFine : EventuallyColdSelectedRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmSelectedQuarterFineCountsAndFilling r₀ A₀ W ε δ 0 clearance) := by
    simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
      hFineCounts ⟨hε.le, hSmall.trans (min_le_right _ _)⟩ hInput'
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρzero)
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρzero
  have hData : EventuallyColdSelectedRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun full w τ K μ _ S ↦ 4 * arm ≤ w.scatteringLength * τ.val⁻¹ →
        HardSphereColdQuarterRoundedFillFine A₀ W ε δ r₀ clearance full w τ K μ S) := by
    unfold EventuallyColdSelectedRoundedWitnesses EventuallyWarmRoundedWitnesses at hInput hFine ⊢
    filter_upwards [hInput, hFine] with nominal hnInput hnFine
    filter_upwards [hnInput, hnFine, hZ, hK.eventually_ge_atTop (0 : ℝ)] with i hiInput hiFine hiZ hiK
    filter_upwards [hiInput, hiFine, hiZ] with box hbInput hbFine hbZ
    intro b w τ K μ mesh m r n N V hV hValid _ p fiber coarse sites hC H hHlo hHhi hSites hHome hSep
    exact hardSphereColdQuarterRoundedFillFine_of_terminalCounts b w τ K μ (subperiodWitnessSites V hValid)
      hA₀ hiK hε.le hbZ (hbInput mesh V hV hValid) (hbFine mesh V hV hValid)
        coarse sites hC hHlo hHhi hSites hHome hSep
  have hBarrier := hPressure hε (hSmall.trans (min_le_left _ _)) hData
  have hNative := eventually_nativeHealingClock_ge_of_scaled hρ hClock
  have hCoef : 4 * arm ≤ clockLower * rescaledKineticCoefficient := by
    calc
      _ ≤ 4 * armLimit := mul_le_mul_of_nonneg_left hArm.2 (by norm_num)
      _ = _ := by dsimp only [armLimit]; ring
  unfold EventuallyColdSelectedRoundedWitnesses EventuallyWarmRoundedWitnesses at hBarrier ⊢
  filter_upwards [hBarrier] with nominal hnBarrier
  filter_upwards [hnBarrier, hNative] with i hiBarrier hiClock
  filter_upwards [hiBarrier] with box hbBarrier
  intro b w τ K μ mesh m r n N V hV hValid
  exact hbBarrier mesh V hV hValid (hCoef.trans hiClock)

end
end BoseEinstein

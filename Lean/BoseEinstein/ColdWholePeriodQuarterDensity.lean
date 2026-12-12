import BoseEinstein.WarmSelectedQuarterRetainedHardSphere
import BoseEinstein.WarmSelectedQuarterRetainedBounded
import BoseEinstein.WarmSelectedQuarterBath
import BoseEinstein.SparseProbeWarmBoundedQuarterDensity

/-! The whole-period replant contribution in a sequence of cold gases. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting OAI.HardSphere
open scoped Topology

noncomputable section

/-- In the cold limit the long-root mean alone gives the required active density. -/
theorem eventually_coldWholePeriodQuarterActiveDensity_of_longSupply
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hBase : 0 < base) {ζ gain arm quota : ℝ} (hGain : 0 ≤ gain)
    (hSupply : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S)) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S gain μ quota)
      (4 * (coarseFactor : ℝ)) := by
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  unfold EventuallyWarmRoundedWitnesses at hSupply
  unfold EventuallyColdRoundedWitnesses
  filter_upwards [hSupply] with nominal hNominal
  filter_upwards [hNominal, hPart] with i hi hiPart
  filter_upwards [hi, hiPart] with box hb hbPart
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  obtain ⟨j, hActive, hMean⟩ := hb mesh V hV hValid
  have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
  have hZ := (hbPart (b.particles - j.val) (Nat.sub_le _ _)).1
  rw [Nat.sub_sub_self hj] at hZ
  exact sparseProbeQuarterActiveDensity_of_longRootMean b w τ (mesh.siteCount_pos hBase) S
    hGain μ quota j hZ _ hActive hMean

/-- The bounded and hard-sphere many-period theorems apply at diverging
native inverse temperature whenever its product with the scattering
length tends to zero. -/
theorem exists_eventually_coldWholePeriodQuarterActiveDensity_of_retainedData
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    (hPeriod : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ A D clearance : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hClearance : 0 < clearance)
    (hRange : confinementRange v / v.scatteringLength ≤ A) (M : ℕ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧
      D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (match v with
          | .hardSphere _ => WarmRoundedHardSphereRetainedInput
            (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M
          | .bounded _ => WarmRoundedBoundedRetainedInput
            (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S gain μ quota)
          (4 * (coarseFactor : ℝ))) := by
  have hNativeLimit := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hNative := hNativeLimit.eventually_ge_atTop 1
  cases v with
  | hardSphere a =>
    obtain ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, hSupply⟩ :=
      exists_eventually_warmSelectedHardSphereLongSupply_parameters_of_periodLimit
        a ρ T hρ hρ₀ one_pos le_rfl hNative hPeriod hCoarseFactor hBase hζ hδ hA hD hClearance M
    exact ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, fun hData ↦
      eventually_coldWholePeriodQuarterActiveDensity_of_longSupply
        (.hardSphere a) ρ T hρ hρ₀ hCold hBase hGain.le (hSupply hData)⟩
  | bounded a =>
    let R₀ := confinementRange (.bounded a) / a.scatteringLength
    have hR₀ : 0 ≤ R₀ := div_nonneg (confinementRange_pos (.bounded a)).le a.scatteringLength_pos.le
    obtain ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, hSupply⟩ :=
      exists_eventually_warmSelectedBoundedLongSupply_parameters_of_periodLimit
        a ρ T hρ hρ₀ one_pos le_rfl hNative hPeriod hCoarseFactor hBase hζ hδ hA hD hClearance
        hR₀ le_rfl hRange M
    exact ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, fun hData ↦
      eventually_coldWholePeriodQuarterActiveDensity_of_longSupply
        (.bounded a) ρ T hρ hρ₀ hCold hBase hGain.le (hSupply hData)⟩

/-- The selected coarse filling and native exchange give positive active
quarter density in the many-period cold regime. -/
theorem exists_eventually_coldWholePeriodQuarterActiveDensity_of_selectedFilling
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    (hPeriod : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ D : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ)
    (hFilling : ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ 0)) :
    ∃ gain > 0, ∃ density > 0,
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S gain μ density)
        (4 * (coarseFactor : ℝ)) := by
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hNative := hβ.eventually_ge_atTop (1 : ℝ)
  have hPeriodBound : ∀ᶠ i in atTop,
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ densityDilationHealingLength v (hρ i) ^ 2 := by
    filter_upwards [hPeriod.eventually_lt_const zero_lt_one] with i hi
    let u := (v.densityDilation (hρ i)).scatteringLength
    let τ := densityDilationTemperature (hρ i) (T i)
    let K := densityDilationHealingLength v (hρ i)
    have hu : 0 < u := (v.densityDilation (hρ i)).scatteringLength_pos
    have huK : u * K ^ 2 = 1 := by
      change u * ((Real.sqrt u)⁻¹) ^ 2 = 1
      rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
    change u * scaledInverseTemperature 1 τ < 1 at hi
    rw [sparseProbeWarm_scaledInverseTemperature_one] at hi
    apply (mul_le_mul_iff_right₀ hu).mp
    change u * τ.val⁻¹ ≤ u * K ^ 2
    rw [huK]
    calc
      u * τ.val⁻¹ ≤ (4 * Real.pi) * (u * τ.val⁻¹) :=
        le_mul_of_one_le_left (mul_nonneg hu.le (inv_nonneg.mpr τ.property.le))
          (by linarith only [Real.pi_gt_three])
      _ ≤ 1 := (mul_left_comm (4 * Real.pi) u _).le.trans hi.le
  obtain ⟨r₀, hr₀, clearance, hClear, hFine⟩ :=
    exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange_of_reducedTemperatureLimit
      v ρ T hρ hρ₀ le_rfl zero_lt_one hCold coarseFactor hBase hζ.le hδ hD hExchange
  obtain ⟨M, hCounts⟩ :=
    exists_eventually_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds_of_reducedTemperatureLimit
      coarseFactor v ρ T hρ hρ₀ le_rfl zero_lt_one hCold (base := base) (ζ := ζ)
      (clearance := clearance) hδ hr₀
  have hCount (gain : ℝ) (hg : gain ∈ Ioc (0 : ℝ) 1) :
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ ((0 : ℝ) ^ (3 / 2 : ℝ)) clearance M) :=
    hCounts hg.1.le (hFine ⟨hg.1.le, hg.2⟩
      (by simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using hFilling hg))
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hCoarse⟩ :=
    exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary_of_reducedTemperatureLimit
      coarseFactor v ρ T hρ hρ₀ le_rfl zero_lt_one hCold base ζ hD
  have hOccupancy (gain : ℝ) (hg : 0 ≤ gain) :=
    hCoarse gain hg (eventually_warmRoundedNativeAuxiliary_of_coarseExchange
      coarseFactor v ρ T hρ base ζ gain hl₀ hl₁.le hExchange)
  clear hFine hCounts hCoarse
  cases v with
  | hardSphere a =>
    obtain ⟨A, hA, hData⟩ :=
      exists_eventually_warmSelectedHardSphereRetainedData_of_occupancyAndLowerWithCap_of_periodBound
        a ρ T hρ hρ₀ le_rfl zero_lt_one hCold hPeriodBound hCoarseFactor hBase hζ.le hMass
    obtain ⟨d, hd, hLower⟩ :=
      exists_eventually_warmSelectedHardSphereRetainedLowerWithCap_of_coarseOccupancy_of_periodBound
        a ρ T hρ hρ₀ le_rfl zero_lt_one hCold hPeriod hCoarseFactor hBase (ζ := ζ) hδ hA
    obtain ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, hSupply⟩ :=
      exists_eventually_warmSelectedHardSphereLongSupply_parameters_of_periodLimit
        a ρ T hρ hρ₀ one_pos le_rfl hNative hPeriod hCoarseFactor hBase hζ hδ hA hd hClear M
    have hRetained := hData gain arm δ d clearance M hGain.le hGain₁ (hOccupancy gain hGain.le)
      (hLower M hGain.le hArm hArm₂ hReach (hCount gain ⟨hGain, hGain₁⟩))
    exact ⟨gain, hGain, quota, hQuota, eventually_coldWholePeriodQuarterActiveDensity_of_longSupply
      (.hardSphere a) ρ T hρ hρ₀ hCold hBase hGain.le (hSupply hRetained)⟩
  | bounded a =>
    let R₀ := confinementRange (.bounded a) / a.scatteringLength
    have hR₀ : 0 ≤ R₀ := div_nonneg (confinementRange_pos (.bounded a)).le a.scatteringLength_pos.le
    obtain ⟨A, hA, hRA, hData⟩ :=
      exists_eventually_warmSelectedBoundedRetainedData_of_occupancyAndLowerWithCap_of_periodBound
        a ρ T hρ hρ₀ le_rfl zero_lt_one hCold hPeriodBound hCoarseFactor hBase R₀ hζ.le hMass
    obtain ⟨d, hd, hLower⟩ :=
      exists_eventually_warmSelectedBoundedRetainedLowerWithCap_of_coarseOccupancy_of_periodBound
        a ρ T hρ hρ₀ le_rfl zero_lt_one hCold hPeriod hCoarseFactor hBase (ζ := ζ) hδ hA
    obtain ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hReach, hQuota, hSupply⟩ :=
      exists_eventually_warmSelectedBoundedLongSupply_parameters_of_periodLimit
        a ρ T hρ hρ₀ one_pos le_rfl hNative hPeriod hCoarseFactor hBase hζ (by positivity : 0 < δ / 6)
        hA hd hClear hR₀ le_rfl hRA M
    have hRetained := hData gain arm (δ / 6) d clearance M hGain.le hGain₁ (hOccupancy gain hGain.le)
      (hLower M hGain.le hArm hArm₂ hReach (hCount gain ⟨hGain, hGain₁⟩))
    exact ⟨gain, hGain, quota, hQuota, eventually_coldWholePeriodQuarterActiveDensity_of_longSupply
      (.bounded a) ρ T hρ hρ₀ hCold hBase hGain.le (hSupply hRetained)⟩

end
end BoseEinstein

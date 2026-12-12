import BoseEinstein.WarmSelectedQuarterRetainedHardSphere
import BoseEinstein.WarmSelectedQuarterRetainedBounded
import BoseEinstein.WarmSelectedQuarterBath

/-! Warm pressure and occupation for the selected large coarse layout. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

noncomputable section

/-- Fix the native auxiliary scale, quarter gain, and odd arm before
testing the actual coarse filling, occupancy, and auxiliary estimates. -/
theorem exists_eventually_warmSelectedHardSphereQuarterPressureAndTail_of_nativeAuxiliaryAndLower
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ Daux δ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
      ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hOccupancy⟩ :=
    exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary coarseFactor (.hardSphere a)
      ρ T hρ hρ₀ hθ hθ₁ hWarm base ζ hDaux
  obtain ⟨A, hA, hData⟩ := exists_eventually_warmSelectedHardSphereRetainedData_of_occupancyAndLowerWithCap
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase hζ.le hMass
  obtain ⟨D, hD, hLower⟩ := exists_eventually_warmSelectedHardSphereRetainedLowerWithCap_of_coarseOccupancy
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase (ζ := ζ) hδ hA
  obtain ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, hLong⟩ :=
    exists_eventually_warmSelectedHardSphereLongSupply_parameters a ρ T hρ hρ₀ hθ hWarm hCoarseFactor hBase hζ hδ hA hD hClearance M
  refine ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota, fun hAux hCoarse ↦ ?_⟩
  have hOcc := hOccupancy gain hGain.le hAux
  exact exists_eventually_warmSelectedQuarterPressureAndLongOccupationTail_of_occupancyAndRetained hCoarseFactor
    (.hardSphere a) ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi hQuota hMass hOcc
    (hLong (hData gain arm δ D clearance M hGain.le hGainHi hOcc
      (hLower M hGain.le hArm hArmHi hRange hCoarse)))

/-- Fix the auxiliary scale, gain, and odd arm before testing the native
bounded coarse filling, relative occupancy, and auxiliary estimates. -/
theorem exists_eventually_warmSelectedBoundedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ Daux δ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
      ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  let R₀ := confinementRange (.bounded a) / a.scatteringLength
  have hR₀ : 0 ≤ R₀ := div_nonneg (confinementRange_pos (.bounded a)).le a.scatteringLength_pos.le
  have hδ' : 0 < δ / 6 := by positivity
  obtain ⟨l₀, mass, hl₀, hl₁, hMass, hOccupancy⟩ :=
    exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary coarseFactor (.bounded a)
      ρ T hρ hρ₀ hθ hθ₁ hWarm base ζ hDaux
  obtain ⟨A, hA, hRA, hData⟩ := exists_eventually_warmSelectedBoundedRetainedData_of_occupancyAndLowerWithCap
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase R₀ hζ.le hMass
  obtain ⟨D, hD, hLower⟩ := exists_eventually_warmSelectedBoundedRetainedLowerWithCap_of_coarseOccupancy
    a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase (ζ := ζ) hδ hA
  obtain ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, hLong⟩ :=
    exists_eventually_warmSelectedBoundedLongSupply_parameters a ρ T hρ hρ₀ hθ hWarm hCoarseFactor hBase hζ hδ' hA hD hClearance
      hR₀ le_rfl hRA M
  refine ⟨l₀, gain, arm, quota, hl₀, hl₁, hGain, hGainHi, hArm, hArmHi, hQuota, fun hAux hCoarse ↦ ?_⟩
  have hOcc := hOccupancy gain hGain.le hAux
  exact exists_eventually_warmSelectedQuarterPressureAndLongOccupationTail_of_occupancyAndRetained hCoarseFactor
    (.bounded a) ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi hQuota hMass hOcc
    (hLong (hData gain arm (δ / 6) D clearance M hGain.le hGainHi hOcc
      (hLower M hGain.le hArm hArmHi hRange hCoarse)))

/-- Native repulsive exchange and the physical coarse filling and occupancy
estimates give the actual warm negative pressure and long-occupation tail.
The auxiliary scale, gain and arm are selected before their witness inputs. -/
theorem exists_eventually_warmSelectedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ Daux δ clearance : ℝ}
    (hζ : ζ < 1) (hDaux : 0 ≤ Daux) (hδ : 0 < δ) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ l₀ gain arm quota : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ gain ≤ 1 ∧
      0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmRoundedQuarterNativeAuxiliary Daux l₀ gain) →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
      ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  cases v with
  | hardSphere a =>
    exact exists_eventually_warmSelectedHardSphereQuarterPressureAndTail_of_nativeAuxiliaryAndLower
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase hζ hDaux hδ hClearance M
  | bounded a =>
    exact exists_eventually_warmSelectedBoundedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
      a ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase hζ hDaux hδ hClearance M

/-- The same native exchange input supplies weighted occupancy and both
fine multiple-count bounds for the original quarter probes. -/
theorem exists_eventually_warmSelectedQuarterPressureAndTail_of_canonicalExchangeAndActiveFilling
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ D : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ))) →
      ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (fun b w τ _ _ _ S ↦
          WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
          WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S)) := by
  obtain ⟨r₀, hr₀, clearance, hClearance, hFine⟩ :=
    exists_eventually_warmSelectedQuarterFineCountsAndFilling_of_canonicalExchange
      v ρ T hρ hρ₀ hθ hθ₁ hWarm coarseFactor hBase hζ.le hδ hD hExchange
  obtain ⟨M, hLower⟩ := exists_eventually_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds
    coarseFactor v ρ T hρ hρ₀ hθ hθ₁ hWarm (base := base) (ζ := ζ)
    (clearance := clearance) hδ hr₀
  obtain ⟨width, gain, arm, quota, hWidth, hWidth₁, hGain, hGain₁, hArm, hArm₂, hQuota, hPressure⟩ :=
    exists_eventually_warmSelectedQuarterPressureAndTail_of_nativeAuxiliaryAndCoarse
      v ρ T hρ hρ₀ hθ hθ₁ hWarm hCoarseFactor hBase hζ hD hδ hClearance M
  have hAux := eventually_warmRoundedNativeAuxiliary_of_coarseExchange
    coarseFactor v ρ T hρ base ζ gain hWidth hWidth₁.le hExchange
  exact ⟨gain, arm, quota, hGain, hGain₁, hArm, hArm₂, hQuota,
    fun hFill ↦ hPressure hAux (hLower hGain.le (hFine ⟨hGain.le, hGain₁⟩ hFill))⟩

end
end BoseEinstein

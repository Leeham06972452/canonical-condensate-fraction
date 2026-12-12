import BoseEinstein.ColdNativeHardSphereEndpoint
import BoseEinstein.ColdNativeBoundedTerminalDiameter
import BoseEinstein.BelowCriticalPhysicalPathReduction

/-! # Both cold canonical endpoints from the physical joint site tests -/

namespace BoseEinstein

open Filter Set OAI.HardSphere
open scoped ENNReal Topology

/-- The verified diameter bounds supply the additional path input for both
physical interactions. -/
theorem belowCriticalColdSubperiodPathBounds_of_siteBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ a coarseMultiplier : ℝ}
    (hSites : BelowCriticalColdSubperiodSiteBounds v ρ T hρ base ζ a coarseMultiplier) :
    BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a coarseMultiplier := by
  cases v with
  | hardSphere s =>
    exact belowCriticalColdSubperiodPathBounds_hardSphere_of_siteBounds s ρ T hρ hρ₀ hCold hBase hSites
  | bounded w =>
    exact belowCriticalColdSubperiodPathBounds_of_jointSites_and_diameter hSites
      (fun _ hε ↦ eventually_canonicalBoundedSubperiodTerminalTrimmedDiameterCost_cold_on_roundedMeshes
        w ρ T hρ hρ₀ hCold hBase hε coarseMultiplier)

/-- At zero limiting reduced temperature the endpoint follows from the joint
site tests on the actual rounded meshes. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldSiteBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    (hSites : BelowCriticalColdSubperiodSiteBounds v ρ T hρ base ζ a) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) :=
  eventually_openCycleEndpointAverage_ge_of_coldPathBounds v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha
    (belowCriticalColdSubperiodPathBounds_of_siteBounds v ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hCold (by omega) hSites)

/-- The manuscript statements follow from the joint cold site tests and the
warm terminal rectangles, with the original order of limits. -/
theorem standaloneTheorem1_and_corollary2_of_coldSites_and_warmRectangles
    (hCold : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ (base : ℕ) (ζ a : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
        0 ≤ ζ ∧ (base : ℝ) ^ ζ = 2 ∧ 0 < a ∧ BelowCriticalColdSubperiodSiteBounds v ρ T hρ base ζ a)
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmRectangleBounds v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_coldPaths_and_warmRectangles ?_ hWarm
  intro v ρ T hρ hρ₀ hT
  obtain ⟨base, ζ, a, hBase, hContract, hζ, hζb, ha, hSites⟩ := hCold v ρ T hρ hρ₀ hT
  exact ⟨base, ζ, a, hBase, hContract, hζ, hζb, ha,
    belowCriticalColdSubperiodPathBounds_of_siteBounds v ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hT (by omega) hSites⟩

end BoseEinstein

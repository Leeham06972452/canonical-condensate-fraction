import BoseEinstein.ColdNativePathAssembly
import BoseEinstein.ColdNativeRoundedTerminalDiameter
import BoseEinstein.BelowCriticalColdEndpointFromPaths

/-! # The hard-sphere cold endpoint from the four physical site tests -/

namespace BoseEinstein

open Filter Set
open scoped ENNReal Topology

/-- Only the four joint tests of the actual rounded cold subperiod law.
The endpoint population and diameter inputs are supplied separately. -/
def BelowCriticalColdSubperiodSiteBounds (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ a : ℝ) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ pTest : ℝ≥0∞, 0 < pTest → pTest ≤ 1 → ∃ threshold > (0 : ℝ),
    ∀ t₀ ∈ Ioo (0 : ℝ) threshold, ∃ capA capV : ℝ → ℕ,
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let f := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
        let m := mesh.siteCount
        let R := torusMeshWidth b.side m
        let r := t₀ * R ^ 2
        let l := τ.val⁻¹ / 2 - r
        let u := f.scatteringLength
        ∀ hr : 0 < r,
          CanonicalSubperiodJointSiteBounds b r R u (u ^ (1 / 16 : ℝ))
            (capA nominal) (capV nominal) (m := m) (canonicalSubperiodLiftedMeasure b f τ l hr)
            (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel) (4 * K / R) ζ (a * R ^ 3 / 2) pTest

/-- The actual hard-sphere terminal diameter estimate supplies the second
clause of the cold subperiod path bounds. -/
theorem belowCriticalColdSubperiodPathBounds_hardSphere_of_siteBounds
    (s : {s : ℝ // 0 < s}) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ a coarseMultiplier : ℝ}
    (hSites : BelowCriticalColdSubperiodSiteBounds (.hardSphere s) ρ T hρ base ζ a coarseMultiplier) :
    BelowCriticalColdSubperiodPathBounds (.hardSphere s) ρ T hρ base ζ a coarseMultiplier :=
  belowCriticalColdSubperiodPathBounds_of_jointSites_and_diameter hSites
    (fun _ hε ↦ eventually_canonicalSubperiodTerminalTrimmedDiameterCost_cold_on_roundedMeshes
      s ρ T hρ hρ₀ hCold hBase hε coarseMultiplier)

/-- At zero limiting reduced temperature the hard-sphere endpoint comparison
needs only the joint site tests on the actual rounded meshes. -/
theorem eventually_openCycleEndpointAverage_ge_hardSphere_of_coldSiteBounds
    (s : {s : ℝ // 0 < s}) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    (hSites : BelowCriticalColdSubperiodSiteBounds (.hardSphere s) ρ T hρ base ζ a) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b (.hardSphere s) (T i) :=
  eventually_openCycleEndpointAverage_ge_of_coldPathBounds (.hardSphere s) ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha
    (belowCriticalColdSubperiodPathBounds_hardSphere_of_siteBounds s ρ T hρ
      (hρ₀.mono_right nhdsWithin_le_nhds) hCold (by omega) hSites)

end BoseEinstein

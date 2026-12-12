import BoseEinstein.BelowCriticalColdSubperiod
import BoseEinstein.CanonicalSubperiodTerminalPopulationUniform

/-! # The population input for the cold endpoint comparison -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped ENNReal Topology

noncomputable section

/-- The physical local occupation probabilities of the cold sequence
converge to the coherent count law on each fixed cube. -/
def BelowCriticalColdNumberLimit (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) : Prop :=
  ∀ a > 0, ∀ k : ℕ, Tendsto (fun p : ℕ × Box ↦
    let b := scaledBox (hρ p.1) p.2
    (canonicalTerminalNumberLaw b (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))
      (localTorusPositionLift b.side ⁻¹' cartesianTerminalCube a)).real {k}) (volumeThenDilute atTop ρ)
    (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 a) (condensatePhaseLaw 1)
      (fun (z : ℂ) _ ↦ z)).real {k}))

/-- The remaining path statistics on the actual rounded density-one meshes.
The total population error is handled by the separate occupation limit. -/
def BelowCriticalColdSubperiodPathBounds (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ a : ℝ) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ ε > 0, ∀ pTest : ℝ≥0∞, 0 < pTest → pTest ≤ 1 → ∃ threshold > (0 : ℝ),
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
            (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel) (4 * K / R) ζ (a * R ^ 3 / 2) pTest ∧
          ∀ {n : ℕ}, 0 < n →
            let w := t₀ ^ (1 / 4 : ℝ)
            let width := torusTerminalCubeWidth b.side m n w
            (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
            ∀ (site : Child m) (cell : Child n), canonicalSubperiodTerminalTrimmedDiameterCost
              b f τ l hr R w (torusTerminalCube b.side site w cell) ≤ ε

/-- The fixed-cube number laws supply the population part of the statistical
premise used by the physical endpoint comparison. -/
theorem BelowCriticalColdSubperiodPathBounds.with_numberLimit
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ a coarseMultiplier : ℝ}
    (hPath : BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a coarseMultiplier)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hBase : 0 < base) (hLaw : BelowCriticalColdNumberLimit v ρ T hρ) :
    BelowCriticalColdSubperiodStatistics v ρ T hρ base ζ a coarseMultiplier := by
  intro ε hε pTest hpTest hpTest₁
  obtain ⟨threshold, hThreshold, hPaths⟩ := hPath ε hε pTest hpTest hpTest₁
  refine ⟨min threshold ((1 / 8 : ℝ) ^ 4), lt_min hThreshold (by norm_num), ?_⟩
  intro t₀ ht
  have ht₀ := ht.1
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h := Real.rpow_le_rpow ht₀.le (ht.2.le.trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h.trans_lt (by norm_num)
  obtain ⟨capA, capV, hPathNom⟩ := hPaths t₀ ⟨ht₀, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨capA, capV, ?_⟩
  have hPopulation := eventually_canonicalSubperiodTerminalCountDeviation_cold_on_roundedMeshes
    v ρ T hρ hρ₀ base ht₀ hw hε hLaw
  filter_upwards [hPopulation, hPathNom] with nominal hPopI hPathI
  filter_upwards [hPopI, hPathI] with i hPopBox hPathBox
  filter_upwards [hPopBox, hPathBox] with box hPop hTests
  intro b f τ K mesh R r l hr
  obtain ⟨hSites, hDiameter⟩ := hTests mesh hr
  refine ⟨hSites, ?_⟩
  intro n hn R' w width hLower hUpper site cell
  have hRound : R ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal ((base : ℝ) * nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  exact ⟨hPop (mesh.siteCount_pos hBase) hn hRound hLower hUpper site cell,
    hDiameter hn hLower hUpper site cell⟩

end
end BoseEinstein

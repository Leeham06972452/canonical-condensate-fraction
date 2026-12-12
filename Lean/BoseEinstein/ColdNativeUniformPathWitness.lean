import BoseEinstein.ColdNativeOrderedPressureFromCoarse
import BoseEinstein.ColdNativeSelectedTerminalClocks

/-! # The joint physical witness in the ordered cold limit -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- The site tests, terminal population and diameter use the same rounded mesh and
physical short clock. The terminal subdivision is fixed before the three ordered limits. -/
def BelowCriticalColdUniformPathWitness (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ a : ℝ) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ ε > 0, ∀ pTest : ℝ≥0∞, 0 < pTest → pTest ≤ 1 → ∃ threshold > (0 : ℝ),
    ∀ t₀ ∈ Ioo (0 : ℝ) threshold, ∃ (capA capV : ℝ → ℕ) (n : ℕ), 0 < n ∧
      t₀ ^ (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) ∧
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
          let w := t₀ ^ (1 / 4 : ℝ)
          let width := torusTerminalCubeWidth b.side m n w
          R ∈ Ico nominal ((base : ℝ) * nominal) ∧
          r ∈ Icc (t₀ * nominal ^ 2) (t₀ * ((base : ℝ) * nominal) ^ 2) ∧
          r ≤ b.side.val ^ 2 ∧
          t₀ ^ 2 * R / 4 ≤ width ∧ 2 * width ≤ t₀ ^ 2 * R ∧
          (∀ (site : Child m) (cell : Child n),
            (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell) = width ^ 3) ∧
          ∃ (hr : 0 < r) (hl : 0 < l) (hShort : r < τ.val⁻¹ / 2),
            l + r = τ.val⁻¹ / 2 ∧
            (∀ s : Time, suffixTime (subperiodCutTime l r hl hr) (reverseTime s) =
              reverseTime (prefixTime (canonicalColdArmClock τ r hr hShort) s)) ∧
            IsProbabilityMeasure (canonicalSubperiodLiftedMeasure b f τ l hr) ∧
            CanonicalSubperiodTerminalStatisticalBounds b f τ l hr f.scatteringLength t₀ a 1
              (4 * K / R) ζ ε (capA nominal) (capV nominal) m
              (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel) pTest

/-- Independently ordered attractive and repulsive estimates apply to one and the same
balanced witness, with the chemical potential fixed by physical density dilation. -/
theorem belowCriticalColdSparsePressures_of_orderedFields
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ gain mass ε density coarseMultiplier : ℝ}
    (hGain : 0 < gain) (hMass : 0 ≤ mass) (hε : 0 < ε) (hDensity : 0 < density)
    (hAttractive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b f τ S gain μ mass) coarseMultiplier)
    (hRepulsive : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b f τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b f τ S ε μ density) coarseMultiplier) :
    BelowCriticalColdSparsePressures v ρ T hρ base ζ coarseMultiplier := by
  refine ⟨gain, mass, ε, density, hGain, hMass, hε, hDensity, ?_⟩
  unfold EventuallyColdRoundedWitnesses at hAttractive hRepulsive
  filter_upwards [hAttractive, hRepulsive] with nominal hAttractiveI hRepulsiveI
  filter_upwards [hAttractiveI, hRepulsiveI] with i hAttractiveBox hRepulsiveBox
  filter_upwards [hAttractiveBox, hRepulsiveBox] with box hAttractiveMesh hRepulsiveMesh
  intro b f τ K μ mesh m R coarse fine V hV hValid
  exact ⟨hAttractiveMesh mesh V hV hValid, hRepulsiveMesh mesh V hV hValid⟩

set_option maxHeartbeats 1600000 in
/-- Both physical interactions admit the uniform path witness from their two
ordered field estimates. The population input comes from the physical cold
local limit. Positivity and equality of the physical clocks are built on the
same half-path probability as the four joint site tests and diameter estimate. -/
theorem exists_belowCriticalColdUniformPathWitness_of_sparsePressures
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ coarseMultiplier : ℝ}
    (hPressure : BelowCriticalColdSparsePressures v ρ T hρ base ζ coarseMultiplier) :
    ∃ a > (0 : ℝ), BelowCriticalColdUniformPathWitness v ρ T hρ base ζ a coarseMultiplier := by
  obtain ⟨a, ha, hSites⟩ :=
    belowCriticalColdSubperiodSiteBounds_of_sparsePressures v ρ T hρ hρ₀ hCold hBase hPressure
  have hPaths := belowCriticalColdSubperiodPathBounds_of_siteBounds v ρ T hρ hρ₀ hCold hBase hSites
  have hStatistics := hPaths.with_numberLimit hρ₀ hBase
    ((belowCriticalColdLocalLimit_from_physical v ρ T hρ hρ₀ hCold).numberLimit hρ₀)
  have hPartition := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  refine ⟨a, ha, ?_⟩
  intro ε hε p hp hpOne
  obtain ⟨threshold, hThreshold, hStat⟩ := hStatistics ε hε p hp hpOne
  refine ⟨min threshold ((1 / 8 : ℝ) ^ 4), lt_min hThreshold (by norm_num), ?_⟩
  intro t₀ ht
  have htTrim := ht.2.le.trans (min_le_right threshold ((1 / 8 : ℝ) ^ 4))
  have htOne := htTrim.trans (by norm_num : ((1 / 8 : ℝ) ^ 4) ≤ 1)
  have hw : t₀ ^ (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := by
    refine ⟨Real.rpow_nonneg ht.1.le _, ?_⟩
    have h := Real.rpow_le_rpow ht.1.le htTrim (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  obtain ⟨n, hn, hWidths⟩ := exists_torusTerminalCube_subdivision_uniform ht.1 htOne hw.2
  obtain ⟨capA, capV, hStatNom⟩ := hStat t₀ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨capA, capV, n, hn, hw, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hStatNom] with nominal hNom hStatI
  have hClocks := eventually_roundedColdSubperiod_clocks v ρ T hρ hCold hBase hNom ht.1 coarseMultiplier
  filter_upwards [hClocks, hPartition, hStatI] with i hClockMesh hZBox hStatBox
  filter_upwards [hZBox, hStatBox] with box hZ hStatMesh
  intro b f τ K mesh m R r l w width
  have hm := mesh.siteCount_pos hBase
  have hRound : R ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR := hNom.trans_le hRound.1
  have hRSide : R ≤ b.side.val :=
    div_le_self b.side.property.le (Nat.one_le_cast.2 hm)
  have hTimeSide : r ≤ b.side.val ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg R) htOne).trans (pow_le_pow_left₀ hR.le hRSide 2)
  have hTimeBand : r ∈ Icc (t₀ * nominal ^ 2) (t₀ * ((base : ℝ) * nominal) ^ 2) :=
    ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNom.le hRound.1 _) ht.1.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRound.2.le _) ht.1.le⟩
  obtain ⟨hWidthLo, hWidthHi⟩ := hWidths b.side hm
  have hWidth : 0 ≤ width := (by positivity : 0 ≤ t₀ ^ 2 * R / 4).trans hWidthLo
  have hVolume (site : Child m) (cell : Child n) :
      (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell) = width ^ 3 := by
    rw [Measure.real, volume_torusTerminalCube b.side hm hn site cell hw.1 (hw.2.trans (by norm_num)),
      ENNReal.toReal_ofReal (pow_nonneg hWidth 3)]
  obtain ⟨hr, hl⟩ := hClockMesh b.side mesh
  have hShort : r < τ.val⁻¹ / 2 := sub_pos.mp hl
  have hElapsed : l + r = τ.val⁻¹ / 2 := sub_add_cancel _ _
  exact ⟨hRound, hTimeBand, hTimeSide, hWidthLo, hWidthHi, hVolume, hr, hl, hShort, hElapsed,
    canonicalSubperiod_outwardClock τ hl hr hElapsed hShort,
    isProbabilityMeasure_canonicalSubperiodLiftedMeasure b f τ hl hr hElapsed hZ,
    hStatMesh mesh hr⟩

/-- On the chosen positive-volume cells the same uniform witness supplies
the two terminal errors required in the path comparison. -/
theorem CanonicalSubperiodTerminalStatisticalBounds.terminalErrors_of_width
    {b : Box} {v : Interaction} {T : Temperature} {l r : ℝ} {hr : 0 < r}
    {u t₀ a e period ζ ε : ℝ} {anchorCap visitorCap m coarse fine : ℕ} {pTest : ℝ≥0∞}
    (h : CanonicalSubperiodTerminalStatisticalBounds b v T l hr u t₀ a e period ζ ε
      anchorCap visitorCap m coarse fine pTest)
    {n : ℕ} (hn : 0 < n)
    (hLower : t₀ ^ 2 * torusMeshWidth b.side m / 4 ≤ torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ)))
    (hUpper : 2 * torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ)) ≤ t₀ ^ 2 * torusMeshWidth b.side m)
    (site : Child m) (cell : Child n) :
    let Q := torusTerminalCube b.side site (t₀ ^ (1 / 4 : ℝ)) cell
    canonicalSubperiodTerminalCountDeviation b v T Q e ≤ ε ∧
      canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr (torusMeshWidth b.side m) (t₀ ^ (1 / 4 : ℝ)) Q ≤ ε :=
  h.countAndDiameter hn (pow_le_pow_left₀
    (div_nonneg (mul_nonneg (sq_nonneg t₀) (div_nonneg b.side.property.le (Nat.cast_nonneg _))) (by norm_num))
    hLower 3) hUpper site cell

/-- A full-path coupling of the selected law reads the same diameter loss,
normalized by the actual terminal volume, on each admissible cube. -/
theorem CanonicalSubperiodTerminalStatisticalBounds.selectionPathTerminalErrors
    {b : Box} {v : Interaction} {T : Temperature} {l r : ℝ} {hr : 0 < r}
    {u t₀ a e period ζ ε : ℝ} {anchorCap visitorCap m coarse fine : ℕ} {pTest : ℝ≥0∞}
    (h : CanonicalSubperiodTerminalStatisticalBounds b v T l hr u t₀ a e period ζ ε
      anchorCap visitorCap m coarse fine pTest)
    (hl : 0 < l) (ht₀ : 0 < t₀) (hm : 0 < m) {n : ℕ} (hn : 0 < n)
    (hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2)
    (hLower : t₀ ^ 2 * torusMeshWidth b.side m / 4 ≤ torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ)))
    (hUpper : 2 * torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ)) ≤ t₀ ^ 2 * torusMeshWidth b.side m)
    {P : Measure (CanonicalSubperiodPathSelectionSample b)}
    (hPath : MeasurePreserving (canonicalSubperiodPathSelectionPath b) P
      (canonicalSubperiodLiftedMeasure b v T l hr))
    (site : Child m) (cell : Child n) :
    let R := torusMeshWidth b.side m
    let w := t₀ ^ (1 / 4 : ℝ)
    let width := torusTerminalCubeWidth b.side m n w
    let Q := torusTerminalCube b.side site w cell
    canonicalSubperiodTerminalCountDeviation b v T Q e ≤ ε ∧
      (∫ p, (canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q
        (canonicalSubperiodPathSelectionPath b p) : ℝ) / width ^ 3 ∂P) ≤ ε := by
  intro R w width Q
  have hWidth : 0 < width := torusTerminalCubeWidth_pos b.side hm hn hw
  have hVolume : (volume : Measure (Torus b.side)).real Q = width ^ 3 := by
    rw [Measure.real, volume_torusTerminalCube b.side hm hn site cell (Real.rpow_nonneg ht₀.le _) hw.le,
      ENNReal.toReal_ofReal (pow_nonneg hWidth.le 3)]
  have hVol : 0 < (volume : Measure (Torus b.side)).real Q := hVolume ▸ pow_pos hWidth 3
  obtain ⟨hCount, hDiameter⟩ := h.terminalErrors_of_width hn hLower hUpper site cell
  rw [canonicalSubperiodTerminalTrimmedDiameterCost_eq_selectionPathIntegral b v T hl hr R w
    (measurableSet_torusTerminalCube b.side site w cell) hVol hPath, hVolume] at hDiameter
  exact ⟨hCount, hDiameter⟩

/-- The physical endpoint comparison can use the joint statistics of the
uniform witness on every admissible terminal subdivision. -/
theorem BelowCriticalColdUniformPathWitness.statistics
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ a coarseMultiplier : ℝ}
    (h : BelowCriticalColdUniformPathWitness v ρ T hρ base ζ a coarseMultiplier) :
    BelowCriticalColdSubperiodStatistics v ρ T hρ base ζ a coarseMultiplier := by
  intro ε hε p hp hpOne
  obtain ⟨threshold, hThreshold, hWitness⟩ := h ε hε p hp hpOne
  refine ⟨threshold, hThreshold, fun t₀ ht ↦ ?_⟩
  obtain ⟨capA, capV, _, _, _, hWitnessNom⟩ := hWitness t₀ ht
  refine ⟨capA, capV, ?_⟩
  filter_upwards [hWitnessNom] with nominal hWitnessI
  filter_upwards [hWitnessI] with i hWitnessBox
  filter_upwards [hWitnessBox] with box hWitnessMesh
  intro b f τ K mesh R r l hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hStat⟩ := hWitnessMesh mesh
  exact hStat

/-- The strengthened witness supplies the exact path premise of the original
standalone reduction, with the original quantifier over subdivisions. -/
theorem BelowCriticalColdUniformPathWitness.pathBounds
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ a coarseMultiplier : ℝ}
    (h : BelowCriticalColdUniformPathWitness v ρ T hρ base ζ a coarseMultiplier) :
    BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a coarseMultiplier := by
  intro ε hε p hp hpOne
  obtain ⟨threshold, hThreshold, hStat⟩ := h.statistics ε hε p hp hpOne
  refine ⟨threshold, hThreshold, fun t₀ ht ↦ ?_⟩
  obtain ⟨capA, capV, hStatNom⟩ := hStat t₀ ht
  refine ⟨capA, capV, ?_⟩
  filter_upwards [hStatNom] with nominal hStatI
  filter_upwards [hStatI] with i hStatBox
  filter_upwards [hStatBox] with box hStatMesh
  intro b f τ K mesh m R r l u hr
  have hMesh := hStatMesh mesh hr
  refine ⟨hMesh.siteTests, ?_⟩
  intro n hn w width hLo hHi site cell
  exact (hMesh.countAndDiameter hn hLo hHi site cell).2

end
end BoseEinstein

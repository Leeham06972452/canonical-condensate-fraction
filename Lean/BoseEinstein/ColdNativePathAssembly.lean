import BoseEinstein.BelowCriticalColdTerminalPopulation
import BoseEinstein.CanonicalSubperiodColdBalancedTails
import BoseEinstein.CanonicalSubperiodPhaseStationarity

/-! # Finite-box assembly of the physical cold subperiod tests -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

noncomputable section

section

variable (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ}
  (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "μ" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap
local notation "close" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap
local notation "shortage" => canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap

include hl ht in
/-- The physical joint-site bounds can use a single close-pair estimate on the
canonical cut. The other tests use their native fine-mesh witnesses. -/
theorem canonicalSubperiodJointSiteBounds_of_fineSiteTails_and_cutClose
    (hZ : 0 < interactionPartitionFunction b v T)
    {m n L : ℕ} (hMesh : m = n * L) {period ζ quota : ℝ} {p : ℝ≥0∞}
    (hTails : ∀ (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n L period ζ V),
      let S := subperiodWitnessSites V (fun w hw j ↦ hMesh.symm ▸ hV.2.1 w hw j)
      μ {x | ∀ i ∈ S, visitor i x} ≤ p ^ S.card ∧
        μ {x | ∀ i ∈ S, irregular i x} ≤ p ^ S.card ∧
        μ {x | ∀ i ∈ S, shortage quota i x} ≤ p ^ S.card)
    (hCutClose : ∀ (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n L period ζ V),
      let S := subperiodWitnessSites V (fun w hw j ↦ hMesh.symm ▸ hV.2.1 w hw j)
      canonicalCutLaw b v T {x | ∀ i ∈ S, subperiodConfigurationClosePair b
        {y | torusDistance b.side (torusMeshCenter b.side i) y < 200 * radius} clearance x} ≤ p ^ S.card) :
    CanonicalSubperiodJointSiteBounds b r radius regularity clearance anchorCap visitorCap
      (m := m) μ n L period ζ quota p := by
  have liftTest (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n L period ζ V)
      (test : Child m → Lift → Prop) :
      {x | ∀ w ∈ V, subperiodFineSiteTest test x w} =
        {x | ∀ i ∈ subperiodWitnessSites V (fun w hw j ↦ hMesh.symm ▸ hV.2.1 w hw j), test i x} := by
    ext x
    exact (forall_mem_subperiodWitnessSites_iff V _ test x).symm
  constructor
  · intro V hV
    rw [liftTest V hV visitor]
    simpa only [card_subperiodWitnessSites] using (hTails V hV).1
  · intro V hV
    rw [liftTest V hV irregular]
    simpa only [card_subperiodWitnessSites] using (hTails V hV).2.1
  · intro V hV phase
    rw [liftTest V hV (close phase),
      measure_canonicalSubperiodLiftedMeasure_closeFailure_eq_cutLaw b v T hl hr ht hZ
        radius regularity clearance anchorCap visitorCap]
    simpa only [card_subperiodWitnessSites] using hCutClose V hV
  · intro V hV
    rw [liftTest V hV (shortage quota)]
    simpa only [card_subperiodWitnessSites] using (hTails V hV).2.2

omit hl ht in
/-- A single geometric bound at the canonical cut gives all three physical
close tails in the natural witness coordinates. -/
theorem measure_canonicalSubperiodWitness_closeFailure_eq_cutLaw
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (phase : Fin 3) :
    μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) (close phase) x w} =
      canonicalCutLaw b v T {x | ∀ i ∈ subperiodWitnessSites V hValid, subperiodConfigurationClosePair b
        {y | torusDistance b.side (torusMeshCenter b.side i) y < 200 * radius} clearance x} := by
  have hEvent : {x : Lift | ∀ w ∈ V, subperiodFineSiteTest (m := m) (close phase) x w} =
      {x : Lift | ∀ i ∈ subperiodWitnessSites V hValid, close phase i x} := by
    ext x
    exact (forall_mem_subperiodWitnessSites_iff V hValid (close phase) x).symm
  rw [hEvent, measure_canonicalSubperiodLiftedMeasure_closeFailure_eq_cutLaw b v T hl hr ht hZ
    radius regularity clearance anchorCap visitorCap]

end

/-- The short clock has positive duration and fits strictly inside the
physical half-period on every rounded mesh of a fixed nominal width. -/
theorem eventually_roundedColdSubperiod_clocks (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {nominal t₀ : ℝ} (hNominal : 0 < nominal) (ht₀ : 0 < t₀)
    (coarseMultiplier : ℝ := 4) :
    ∀ᶠ i in atTop, ∀ (side : SideLength),
      ∀ mesh : RoundedCondensateMesh (base : ℝ)
          (coarseMultiplier * densityDilationHealingLength v (hρ i)) nominal side.val,
        let R := torusMeshWidth side mesh.siteCount
        let r := t₀ * R ^ 2
        let l := (densityDilationTemperature (hρ i) (T i)).val⁻¹ / 2 - r
        0 < r ∧ 0 < l := by
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  filter_upwards [hβ.eventually_gt_atTop (2 * (t₀ * ((base : ℝ) * nominal) ^ 2))] with i hi
  intro side mesh R r l
  have hRound : R ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR := hNominal.trans_le hRound.1
  have hMax : r ≤ t₀ * ((base : ℝ) * nominal) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRound.2.le _) ht₀.le
  exact ⟨mul_pos ht₀ (pow_pos hR _), by dsimp only [l]; linarith only [hi, hMax]⟩

/-- The static shortage inputs have an arbitrarily small thermal error for
each fixed nominal width, uniformly on the rounded density-one meshes. -/
theorem eventually_roundedColdSubperiod_staticScales
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {nominal δ : ℝ} (hNominal : 0 < nominal) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      0 < interactionPartitionFunction b (v.densityDilation (hρ i)) τ ∧
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
        let R := torusMeshWidth b.side mesh.siteCount
        R / 8 < b.side.val / 2 ∧ τ.val * ((b.particles : ℝ) / b.side.val ^ 3) * R ^ 2 ≤ δ := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let Rmax := (base : ℝ) * nominal
  have hτ : Tendsto (fun i ↦ (τ i).val) atTop (𝓝 0) := by
    simpa only [τ, densityDilationTemperature_eq_reducedTemperature, mul_zero] using
      hCold.const_mul (idealTemperature 1)
  have hThermal : Tendsto (fun i ↦ (τ i).val * 2 * Rmax ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hτ.mul_const 2).mul_const (Rmax ^ 2)
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  filter_upwards [hZ, (tendsto_order.1 hThermal).2 δ hδ] with i hiZ hiThermal
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hiZ, hDensity] with box hbZ hbDensity
  let b := scaledBox (hρ i) box
  refine ⟨hbZ, fun mesh ↦ ?_⟩
  let R := torusMeshWidth b.side mesh.siteCount
  have hRound : R ∈ Ico nominal Rmax := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 0 < R := hNominal.trans_le hRound.1
  have hSide : R ≤ b.side.val :=
    div_le_self b.side.property.le (Nat.one_le_cast.2 (mesh.siteCount_pos hBase))
  refine ⟨by linarith only [hSide, b.side.property], ?_⟩
  calc
    _ ≤ (τ i).val * 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbDensity.le (τ i).property.le) (sq_nonneg _)
    _ ≤ (τ i).val * 2 * Rmax ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRound.2.le _) (mul_nonneg (τ i).property.le (by norm_num))
    _ ≤ δ := hiThermal.le

/-- The physical quota gives any prescribed positive shortage base once the
nominal side is large. The same bound holds for every larger rounded side. -/
theorem eventually_coldSubperiodShortageBase {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞}
    (hp : 0 < p) (hpOne : p ≤ 1) :
    ∀ᶠ nominal : ℝ in atTop, ∀ R ≥ nominal,
      ENNReal.ofReal (3 * Real.exp (-(a * R ^ 3 / 2))) ≤ p := by
  have hpTop : p ≠ ∞ := ne_top_of_le_ne_top (by simp) hpOne
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpTop
  let z := Real.log (p.toReal / 3)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (-z * 2 / a)] with nominal hOne hScale R hR
  have hR₁ := hOne.trans hR
  have hCube : R ≤ R ^ 3 := by
    have hSq : 1 ≤ R ^ 2 := one_le_pow₀ hR₁
    calc
      R = R * 1 := (mul_one _).symm
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_left hSq (zero_le_one.trans hR₁)
      _ = R ^ 3 := by ring
  have hQuota : -z * 2 ≤ a * R ^ 3 := by
    have := (div_le_iff₀ ha).mp (hScale.trans (hR.trans hCube))
    simpa only [mul_comm] using this
  calc
    _ ≤ ENNReal.ofReal (3 * Real.exp z) := ENNReal.ofReal_le_ofReal (by gcongr; linarith)
    _ = p := by
      rw [show Real.exp z = p.toReal / 3 from Real.exp_log (by positivity),
        show 3 * (p.toReal / 3) = p.toReal by ring, ENNReal.ofReal_toReal hpTop]

/-- Joint site estimates can choose their caps independently of the terminal
diameter estimate. Both use the original order of the three filters. -/
theorem belowCriticalColdSubperiodPathBounds_of_jointSites_and_diameter
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    {base : ℕ} {ζ a coarseMultiplier : ℝ}
    (hSites : ∀ pTest : ℝ≥0∞, 0 < pTest → pTest ≤ 1 → ∃ threshold > (0 : ℝ),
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
              (base ^ mesh.coarseLevel) (base ^ mesh.fineLevel) (4 * K / R) ζ (a * R ^ 3 / 2) pTest)
    (hDiameter : ∀ ε > 0, ∃ threshold > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) threshold,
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
          ∀ hr : 0 < r, ∀ {n : ℕ}, 0 < n →
            let w := t₀ ^ (1 / 4 : ℝ)
            let width := torusTerminalCubeWidth b.side m n w
            (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
            ∀ (site : Child m) (cell : Child n), canonicalSubperiodTerminalTrimmedDiameterCost
              b f τ l hr R w (torusTerminalCube b.side site w cell) ≤ ε) :
    BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a coarseMultiplier := by
  intro ε hε pTest hp hpOne
  obtain ⟨s, hs, hSite⟩ := hSites pTest hp hpOne
  obtain ⟨d, hd, hDiam⟩ := hDiameter ε hε
  refine ⟨min s d, lt_min hs hd, fun t₀ ht ↦ ?_⟩
  obtain ⟨capA, capV, hSiteNom⟩ := hSite t₀ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨capA, capV, ?_⟩
  have hDiamNom := hDiam t₀ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  filter_upwards [hSiteNom, hDiamNom] with nominal hSiteI hDiamI
  filter_upwards [hSiteI, hDiamI] with i hSiteBox hDiamBox
  filter_upwards [hSiteBox, hDiamBox] with box hSiteMesh hDiamMesh
  exact fun mesh hr ↦ ⟨hSiteMesh mesh hr, hDiamMesh mesh hr⟩

end
end BoseEinstein

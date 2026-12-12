import BoseEinstein.WarmTransportHeldSiteEnvelopeScales
import BoseEinstein.WarmTransportHeldUnaryDomination

/-! The actual ordered held intensity comparison on the rounded warm scales. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set MarkedSegment MarkedSegment.WholePeriodBath OpenArmFreezeContext
open scoped Classical ENNReal Topology

open private nativeInverseTemperature_le_scaled from BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000

/-- The uniform normalized home unary envelope and arbitrarily small
clearance loss on the actual rounded mesh in the ordered limit. -/
theorem exists_eventually_roundedWarmHeldSiteEnvelope
    (v : Interaction) (ρ : ℕ → ℝ) (temp : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (temp i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∃ M > (0 : ℝ),
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let T := densityDilationTemperature (hρ i) (temp i)
        let β := scaledInverseTemperature (ρ i) (temp i)
        let v := v.densityDilation (hρ i)
        ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
          let r := torusMeshWidth b.side mesh.siteCount
          let k := ⌊t₀ * r ^ 2 / β⌋₊
          let cap := ⌊r ^ 10⌋₊
          WarmTransportHeldSiteEnvelopeBound b T k v r v.scatteringLength cap cap mesh.siteCount M ε := by
  obtain ⟨threshold, hThreshold, hIntervals⟩ := exists_warmTransportHeldSiteEnvelopeBound_of_intervals
  refine ⟨min threshold ((1 / 8 : ℝ) ^ 4), lt_min hThreshold (by positivity), ?_⟩
  intro t₀ ht
  obtain ⟨htMax, htTrim⟩ := lt_min_iff.mp ht.2
  obtain ⟨M, hM, hEnv⟩ := hIntervals t₀ ⟨ht.1, htMax⟩
  refine ⟨M, hM, ?_⟩
  have htOne : t₀ ≤ 1 := htTrim.le.trans (by norm_num)
  have hTrim : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  let β₀ := (idealTemperature 1 * θ)⁻¹
  let βMin := β₀ / 2
  let βMax := 2 * β₀
  let T (i : ℕ) := densityDilationTemperature (hρ i) (temp i)
  let V (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (V i).scatteringLength
  have hβ₀ : 0 < β₀ := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := by dsimp [βMin]; positivity
  have hβMax : β₀ < βMax := by dsimp [βMax]; linarith only [hβ₀]
  have hβMin' : βMin < β₀ := by dsimp [βMin]; linarith only [hβ₀]
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature ρ temp hρ hθ hWarm).1
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u,V,Interaction.scatteringLength_densityDilation,zero_mul,Function.comp_apply] using
      h.mul_const v.scatteringLength
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((4 * Real.pi * βMax) / t₀)]
    with nominal hNominal hNominalLarge
  have hNominal₀ : 0 < nominal := one_pos.trans_le hNominal
  let RMax := (base : ℝ) * nominal
  have hBase : 0 < base := zero_lt_one.trans hbase
  have hRMax : nominal ≤ RMax := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hBase) hNominal₀.le
  let K := ⌊t₀ * RMax ^ 2 / βMin⌋₊
  let countMax := ⌊RMax ^ 10⌋₊
  obtain ⟨uMax, huMax, LMin, _, hScale⟩ :=
    hEnv hε hNominal₀ hRMax hβMin (hβMin'.trans hβMax).le K countMax
  filter_upwards [hTemp.eventually_const_lt hβMin', hTemp.eventually_lt_const hβMax,
    huLim.eventually_lt_const huMax, eventually_confinementRange_densityDilation_le v ρ hρ hρ₀]
    with i hβLo hβHi huHi hRange
  have hSide : Tendsto (fun box ↦ (scaledBox (hρ i) box).side.val) (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hSide.eventually_ge_atTop LMin] with box hLarge
  intro b T' β v' L mesh r k cap
  have hr : r ∈ Icc nominal RMax := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact ⟨mesh.fineSide_mem.1,mesh.fineSide_mem.2.le⟩
  have hr₀ := hNominal₀.trans_le hr.1
  have hβNative : (T i).val⁻¹ ≤ β := nativeInverseTemperature_le_scaled (hρ i) (temp i)
  have hβBounds : (T i).val⁻¹ ∈ Icc βMin βMax := ⟨hβLo.le,hβHi.le⟩
  have hβ' : βMin ≤ β := hβBounds.1.trans hβNative
  have hk : k ≤ K := by
    apply Nat.floor_mono
    exact (div_le_div_of_nonneg_left (mul_nonneg ht.1.le (sq_nonneg r)) hβMin hβ').trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hr.2 2) ht.1.le) hβMin.le)
  have hCap : cap ≤ countMax := Nat.floor_mono (pow_le_pow_left₀ hr₀.le hr.2 10)
  have hTime : β ≤ t₀ * r ^ 2 := by
    have hβCalc : β = (4 * Real.pi) * (T i).val⁻¹ := by
      rw [show β = scaledInverseTemperature (ρ i) (temp i) from rfl, scaledInverseTemperature_eq_reducedTemperature (hρ i),
        show (T i).val = _ from densityDilationTemperature_eq_reducedTemperature (hρ i) (temp i), div_eq_mul_inv]
    rw [hβCalc]
    have hN : 4 * Real.pi * βMax ≤ t₀ * nominal := by
      simpa only [mul_comm nominal t₀] using (div_le_iff₀ ht.1).mp hNominalLarge
    have hnSq : nominal ≤ r ^ 2 := by
      have hOne : 1 ≤ r := hNominal.trans hr.1
      exact hr.1.trans (by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hOne)])
    exact (mul_le_mul_of_nonneg_left hβBounds.2 (by positivity)).trans
      (hN.trans (mul_le_mul_of_nonneg_left hnSq ht.1.le))
  have hArm := densityDilation_roundedWarmArmDuration_bounds (hρ i) (temp i) ht.1 hTime
  have hMultiplier : 3 * t₀ / (8 * Real.pi) ≤ 2 * t₀ := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
    have hPi := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 16 * Real.pi by linarith only [Real.pi_gt_three]) ht.1.le
    nlinarith only [hPi]
  have hTimeHigh := hArm.2.trans (mul_le_mul_of_nonneg_right hMultiplier (sq_nonneg r))
  have hm := mesh.siteCount_pos hBase
  have hFullWidth : t₀ ^ 2 * r / 4 ≤ torusTerminalCubeWidth b.side mesh.siteCount 1 (t₀ ^ (1 / 4 : ℝ)) := by
    have htSq : t₀ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le htOne 2
    have h : t₀ ^ 2 / 4 ≤ 1 - 2 * t₀ ^ (1 / 4 : ℝ) := by linarith only [hTrim, htSq]
    rw [torusTerminalCubeWidth, Nat.cast_one, div_one]
    change t₀ ^ 2 * r / 4 ≤ r * (1 - 2 * t₀ ^ (1 / 4 : ℝ))
    calc
      _ = r * (t₀ ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hr₀.le
  exact hScale b (T i) (V i) k cap cap r (u i) hr hβBounds hk hCap hCap
    ⟨Interaction.scatteringLength_pos _, huHi⟩ hRange hLarge hArm.1 hTimeHigh hm Nat.one_pos rfl
    (pow_le_pow_left₀ (by positivity) hFullWidth 3)

namespace OpenArmWholePeriodStitch

variable {b : Box} {k l m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (l + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r u : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (l + 1) → X
local notation "coordVolume" => Measure.pi (fun _ : Fin (l + 1) ↦ (volume : Measure X))
local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r u (u ^ (1 / 16 : ℝ)) cap visitors fill
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r u (u ^ (1 / 16 : ℝ)) cap visitors fill mark hRoot hFrozen
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "event" => s.warmTransportClosedRetainedHeldEvent t mark hRoot r

/-- The rounded envelope yields the multiplicative comparison with the
prescribed loss for every terminal region of positive marking volume. -/
theorem ae_warmTransportHeldExactIntensity_mul_le_unary_of_siteEnvelope
    (T : Temperature) (hArmTime : s.armDuration.val = wholePeriodSegmentDuration T k / 2)
    (hHalf : s.halfTime.val = (wholePeriodCanonicalHalfTime T).val)
    {M ε : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hu : 0 ≤ u)
    (hEnvelope : WarmTransportHeldSiteEnvelopeBound b T k v r u cap visitors m M ε)
    (q α : ℝ) (site : Fin 3 → Fin m) {sites U : Set X} (hSites : MeasurableSet sites)
    (hU : MeasurableSet U) (hDenom : 0 < α * (volume : Measure X).real U) (κ : Kernel Held Pos) :
    let μ := (deletionExteriorMeasure ν coordVolume (w q)).restrict (event sites)
    let homeLabels := labels (torusMeshCell b.side site)
    κ =ᵐ[μ] deletionExteriorConditional coordVolume (w q) →
    ∀ᵐ a ∂μ,
      (1 - ε) * ((∑ i ∈ homeLabels a, (κ a).real {u | u i ∈ U}) / (α * (volume : Measure X).real U)) ≤
        deletionEndpointIntensity (μ := volume) (homeLabels a) U α (fun i x ↦ norm i (a, x)) := by
  intro μ homeLabels hκ
  have hBound := hEnvelope.2.2 s t hArmTime hHalf fill q site hSites mark hRoot hFrozen
  have hLocal := s.ae_warmTransportHeldExactIntensity_mul_le_unary t mark hRoot hFrozen v r u (u ^ (1 / 16 : ℝ))
    cap visitors fill q α (torusMeshCell b.side site) sites hU hDenom (Real.rpow_nonneg hu _) hEnvelope.2.1 κ hκ
    (div_nonneg hM (pow_nonneg hr.le _))
    (hBound.mono fun a ha i hi ↦ Eventually.of_forall (ha i hi))
  filter_upwards [hLocal] with a ha
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hEnvelope.1 _) ?_) ha
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hDenom.le

end OpenArmWholePeriodStitch
end
end BoseEinstein

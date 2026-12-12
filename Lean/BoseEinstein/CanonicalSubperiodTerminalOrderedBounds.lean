import BoseEinstein.CanonicalSubperiodTerminalCubeBudget
import BoseEinstein.CanonicalSubperiodTerminalEdgeScales
import BoseEinstein.CanonicalSubperiodTerminalEndpointBudgets
import BoseEinstein.DeletionTransportSubperiodNativeRouteScales

/-! # Ordered comparison on the actual subperiod law -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OpenArmFreezeContext MarkedSegment.WholePeriodBath
open scoped Classical ENNReal Topology

noncomputable section

/-- The physical laws still needed after the subperiod geometry, bath,
recording scale, and terminal profile have been estimated. -/
structure CanonicalSubperiodTerminalStatisticalBounds (b : Box) (v : Interaction) (T : Temperature)
    (l : ℝ) {r : ℝ} (hr : 0 < r) (u t₀ a e period ζ ε : ℝ) (anchorCap visitorCap : ℕ)
    (m coarse fine : ℕ) (pTest : ℝ≥0∞) : Prop where
  siteTests : CanonicalSubperiodJointSiteBounds b r (torusMeshWidth b.side m) u (u ^ (1 / 16 : ℝ))
    anchorCap visitorCap (m := m) (canonicalSubperiodLiftedMeasure b v T l hr) coarse fine period ζ
    (a * (torusMeshWidth b.side m) ^ 3 / 2) pTest
  countAndDiameter : ∀ {n : ℕ}, 0 < n →
    let R := torusMeshWidth b.side m
    let w := t₀ ^ (1 / 4 : ℝ)
    let width := torusTerminalCubeWidth b.side m n w
    (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 → 2 * width ≤ t₀ ^ 2 * R →
    ∀ (site : Child m) (cell : Child n),
      let Q := torusTerminalCube b.side site w cell
      canonicalSubperiodTerminalCountDeviation b v T Q e ≤ ε ∧
        canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q ≤ ε

set_option maxHeartbeats 2600000 in
/-- The physical statistical estimates give a uniform terminal bound after
choosing the recording rate, the bath size, and one subdivision for the
whole torus. The dimensionless duration is fixed before the local caps. -/
theorem exists_eventually_terminalCubeKernelLowerBound_of_subperiodStatisticalBounds
    {ι : Type*} {f : Filter ι} (box : ι → Box) (hSide : Tendsto (fun i ↦ (box i).side.val) f atTop)
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {a δ e d ε densityCap : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδe : δ ≤ e) (he : e ≤ 1)
    (hd : 0 < d) (hε : 0 < ε) (hεOne : ε ≤ 1) (hDensityCap : 0 ≤ densityCap) :
    ∃ pMax : ℝ≥0∞, 0 < pMax ∧ pMax ≤ 1 ∧ ∃ threshold > (0 : ℝ),
      ∀ t₀ ∈ Ioo (0 : ℝ) threshold, ∀ capA capV : ℝ → ℕ,
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ i in f,
        ∀ (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r),
        0 < l → l + r = T.val⁻¹ / 2 → 0 < interactionPartitionFunction (box i) v T →
        0 < (box i).particles → ((box i).particles : ℝ) / (box i).side.val ^ 3 ≤ densityCap →
        confinementRange v ≤ u ^ (4 / 5 : ℝ) →
        ∀ (H J : ℕ) {period ζ : ℝ}, period ≤ (base : ℝ) ^ (J + 1) → 0 ≤ ζ → (base : ℝ) ^ ζ = 2 →
        let b := box i
        let m := base ^ (H + (J + 1))
        let R := torusMeshWidth b.side m
        R ∈ Ico nominal ((base : ℝ) * nominal) → r = t₀ * R ^ 2 →
        CanonicalSubperiodTerminalStatisticalBounds b v T l hr u t₀ a e period ζ ε
          (capA nominal) (capV nominal) m (base ^ H) (base ^ (J + 1)) pMax →
        ∃ n > 0, TerminalCubeKernelLowerBound b v T m n (t₀ ^ (1 / 4 : ℝ)) ((e - 28 * ε) / (1 + d)) := by
  obtain ⟨pMax, hpMax, hpMaxOne, hFailures⟩ := exists_subperiodTerminalFailureBase base hε
  obtain ⟨cA, MA, hcA, hMA, hArms⟩ := exists_uniform_canonicalSubperiodTerminalNativeArmDensityBounds_fixedBath
  obtain ⟨cE, ME, hcE, hME, hEdge⟩ := exists_eventually_subperiodSplitDeficitBoundAE_of_routeBath
  obtain ⟨endpointTime, hEndpointTime, hEndpoint⟩ :=
    exists_eventually_canonicalSubperiodTerminalEndpointBounds_uniformCaps box hSide
      (B := 1) (αmin := 1) le_rfl one_pos hDensityCap hd hε
  let threshold := min ((1 / 8 : ℝ) ^ 4)
    (min endpointTime (min (confinementTimeCap cA MA) (confinementTimeCap cE ME)))
  have hThreshold : 0 < threshold := lt_min (by norm_num) (lt_min hEndpointTime
    (lt_min (confinementTimeCap_pos hcA MA) (confinementTimeCap_pos hcE ME)))
  refine ⟨pMax, hpMax, hpMaxOne, threshold, hThreshold, ?_⟩
  intro t₀ ht capA capV
  have ht₀ : 0 < t₀ := ht.1
  obtain ⟨htTrim, htEndpoint, htA, htE⟩ := by
    simpa only [threshold, lt_min_iff] using ht.2
  have hw₀ : 0 < t₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht₀ _
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h := Real.rpow_le_rpow ht₀.le htTrim.le (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h.trans_lt (by norm_num)
  obtain ⟨lower, upper, hLower, hUpper, hArm⟩ := hArms ht₀ ht₀
  obtain ⟨_, _, hEnd⟩ := hEndpoint t₀ ht₀ htEndpoint
  let cap (R : ℝ) := max (capA R) (capV R)
  have hBase₀ : 0 < base := by omega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_canonicalSubperiodNativeRouteError hBase₀ cap lower upper ha hδ hε] with nominal hNominal hRoute
  let Rmax := (base : ℝ) * nominal
  let rMax := t₀ * Rmax ^ 2
  have hRmax : 1 ≤ Rmax := hNominal.trans (le_mul_of_one_le_left
    (zero_le_one.trans hNominal) (by exact_mod_cast (show 1 ≤ base by omega)))
  have hRmax₀ : 0 < Rmax := zero_lt_one.trans_le hRmax
  have hTimeMax : t₀ ≤ rMax := le_mul_of_one_le_right ht₀.le (one_le_pow₀ hRmax)
  have hrMax : 0 < rMax := ht₀.trans_le hTimeMax
  obtain ⟨q, edge, hq, hqHalf, hqSmall, he₀, hCap, hSelect⟩ :=
    exists_subperiodTerminalRecordingScale_for_roundedBand (cap nominal)
      (B := (base : ℝ)) (zero_le_one.trans hNominal) ha.le (η := ε / 12)
      (by positivity) hpMax (hpMaxOne.trans_lt (by simp) |>.ne)
  have hCapA : capA nominal ≤ cap nominal := le_max_left _ _
  have hCapV : capV nominal ≤ cap nominal := le_max_right _ _
  obtain ⟨hEdgeScale, hEdgeSmall⟩ := hCap (capA nominal) hCapA
  have hRadius : (1 : ℝ) ≤ Rmax := hRmax
  obtain ⟨uA, huA, hBathA⟩ := eventually_subperiodRouteBathBounds_of_intervals box hSide
    ht₀ hTimeMax one_pos hRadius (capV nominal) hMA ht₀ htA.le
  obtain ⟨uE, huE, hBathE⟩ := eventually_subperiodRouteBathBounds_of_intervals box hSide
    ht₀ hTimeMax one_pos hRadius (capV nominal) hME ht₀ htE.le
  have hSmall (s : ℝ) (hs : 0 < s) : ∀ᶠ u : ℝ in 𝓝[>] 0, u < s :=
    (tendsto_order.1 (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)).2 s hs
  filter_upwards [self_mem_nhdsWithin, hSmall uA huA, hSmall uE huE, hRoute,
    eventually_canonicalSubperiodTerminalExclusionCost (cap nominal) lower upper ht₀ hDensityCap hε,
    hEdge box hSide hrMax he₀ (Rmax := Rmax), hEnd (capA nominal) (capV nominal) Rmax hRmax]
    with u hu huA' huE' hRouteU hExclusion hEdgeU hEndU
  filter_upwards [hBathA u hu huA', hBathE u hu huE', hEdgeU, hEndU,
    hSide.eventually_ge_atTop (Real.sqrt rMax)] with i hBathAI hBathEI hEdgeI hEndI hSideI
  intro v T l r hr hl ht hZ hN hDensity hRange H J period ζ hPeriod hζ hζb b m R hRound hTime hStatistics
  let fill : SubperiodSplitArm b := ((⟨0, hN⟩, 0), 0, 0, 0)
  let baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side :=
    fun j d ↦ (((j, d), 0, 0, 0), 0)
  have hR₁ : 1 ≤ R := hNominal.trans hRound.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hRmax' : R ≤ Rmax := hRound.2.le
  have htLo : t₀ ≤ r := hTime ▸ le_mul_of_one_le_right ht₀.le (one_le_pow₀ hR₁)
  have htHi : r ≤ rMax := hTime ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hRmax' 2) ht₀.le
  have hrSide : r ≤ b.side.val ^ 2 := htHi.trans (by
    rw [← Real.sq_sqrt hrMax.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hSideI 2)
  have hClock : 2 * r < T.val⁻¹ := by linarith only [hl, ht]
  have hBA := hBathAI v ⟨htLo, htHi⟩ ⟨hR₁, hRmax'⟩ hTime.le hClock hRange
  have hBE := hBathEI v ⟨htLo, htHi⟩ ⟨hR₁, hRmax'⟩ hTime.le hClock hRange
  let clearance := u ^ (1 / 16 : ℝ)
  have hMean := hEdgeI v l hl hr htHi R clearance (capA nominal) (capV nominal) hRmax' hBE baseline fill
  have hm : 0 < m := pow_pos hBase₀ _
  have hBounds := hArm b v l hr R u clearance (capA nominal) (capV nominal) baseline fill
    hBA hTime.ge hTime.le hl hrSide q hm
  obtain ⟨n, hn, hWidthUpper, _, _, hEnds⟩ :=
    hEndI v T l hr hl ht hZ hRange hDensity baseline fill he₀ hq hqHalf hEdgeScale hEdgeSmall hm 1
      hR₁ hRmax' (by simpa only [one_mul] using one_le_pow₀ hR₁ (n := 2)) hTime.ge
      (by simpa only [one_mul] using hTime.le) (fun τ σ F j hj x ↦ hMean τ σ F j hj x x)
  let w := t₀ ^ (1 / 4 : ℝ)
  have hWidthLower : (t₀ ^ 2 * R / 4) ^ 3 ≤ torusTerminalCubeWidth b.side m n w ^ 3 := by
    let site : Child m := fun _ ↦ ⟨0, hm⟩
    let cell : Child n := fun _ ↦ ⟨0, hn⟩
    have h := (hEnds site cell).1
    change _ ≤ (volume : Measure (Torus b.side)).real (torusTerminalCube b.side site w cell) at h
    rwa [Measure.real, volume_torusTerminalCube b.side hm hn site cell hw₀.le hw.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hw).le _)] at h
  have hSelection := hSelect R hRound
  obtain ⟨hp, hS, hReject, hSite⟩ := hFailures pMax _ le_rfl hSelection
  obtain ⟨hLarge, hClear, hClearR, hCell, hOuter, hInner, hOne, hOverlap, hError⟩ :=
    hRouteU R hRound.1 _ _ hCapA hCapV
  obtain ⟨_, _, _, hExcl⟩ := hExclusion R hR₁ _ _ hCapA hCapV
  have hCounts := hStatistics.countAndDiameter hn hWidthLower hWidthUpper
  refine ⟨n, hn, terminalCubeKernelLowerBound_of_subperiodPhysicalBudgets b v T l hr u clearance
    (capA nominal) (capV nominal) baseline fill hl ht hZ hrSide hN he₀ hq hqHalf hEdgeScale hEdgeSmall
    H J hBase hContract hLower hUpper ha hδ hδe he hd.le hεOne hqSmall hw₀ hw hn hpMaxOne
    hPeriod hζ hζb hBA.range_radius hMean (fun k ↦ hBounds k.1 k.2) hStatistics.siteTests
    (hSelection.trans hpMaxOne) ⟨hp, hS, hReject.le, hSite.le⟩
    ⟨hLarge, hClear, hClearR, hCell, hOuter, hInner, hOne, hOverlap, hError.le⟩
    (fun i k ↦ (hCounts i k).1) (fun i k ↦ (hCounts i k).2)
    (hExcl _ _ (div_nonneg (Nat.cast_nonneg _) (pow_nonneg b.side.property.le _)) hDensity hWidthLower)
    (fun i k ↦ ⟨_, (hEnds i k).2⟩)⟩

end
end BoseEinstein

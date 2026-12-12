import BoseEinstein.WarmTransportCommonHeldEdgeVolume
import BoseEinstein.WarmTransportRoundedHeldSiteEnvelope

/-! A fixed permitted-site lower coefficient on the actual warm clocks. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment MarkedSegment.WholePeriodBath OpenArmFreezeContext
open scoped Classical ENNReal Topology

open private small_positive_rpow diluteThreshold_le_of_intervals diluteLossCoefficient_le_of_intervals
  bathLoss_le_of_time_le from BoseEinstein.OpenArmWholePeriodCanonicalHalfMassScales
open private confinement_loss_le_quarter ofReal_quarter from BoseEinstein.WholePeriodFreezeLossBudget
open private shifted_pair_factor_fraction_le from BoseEinstein.WarmTransportEndpointProfileBudgets
open private nativeInverseTemperature_le_scaled from BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

/-- The fitted retained unary lower coefficient for all physical warm
stitch records at the whole-period clocks. -/
def WarmTransportHeldRouteLowerBound (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
    (r u : ℝ) (cap visitors N : ℕ) (lower : ℝ) : Prop :=
  ∀ (s : OpenArmWholePeriodStitch b k) [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm],
    s.armDuration.val = wholePeriodSegmentDuration T k / 2 → s.halfTime.val = (wholePeriodCanonicalHalfTime T).val →
    ∀ (fill : s.FreezeArm) {n : ℕ} (all : Fin (n + 1) ↪ s.Active),
      s.WarmTransportPermittedRouteLower all v r u (u ^ (1 / 16 : ℝ)) cap visitors fill N (lower / r ^ 3)

/-- The fitted lower coefficient depends on the duration scale, chosen
before the box, clock band, or dilution thresholds. -/
theorem exists_warmTransportHeldRouteLowerBound_of_intervals :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∃ lower > 0,
      ∀ {rMin rMax βMin βMax : ℝ}, 0 < rMin → rMin ≤ rMax → 0 < βMin → βMin ≤ βMax →
      ∀ (K countMax : ℕ), ∃ uMax > (0 : ℝ), ∃ LMin > (0 : ℝ),
        ∀ (b : Box) (T : Temperature) (v : Interaction) (k cap visitors : ℕ) (r u : ℝ),
          r ∈ Icc rMin rMax → T.val⁻¹ ∈ Icc βMin βMax → k ≤ K → cap ≤ countMax → visitors ≤ countMax →
          u ∈ Ioo 0 uMax → confinementRange v ≤ u ^ (4 / 5 : ℝ) → LMin ≤ b.side.val →
          (t₀ / (8 * Real.pi)) * r ^ 2 ≤ armDuration T.val⁻¹ k → armDuration T.val⁻¹ k ≤ 2 * t₀ * r ^ 2 →
          ∀ {N : ℕ}, 0 < N → r = torusMeshWidth b.side N →
            WarmTransportHeldRouteLowerBound b T k v r u cap visitors N lower := by
  obtain ⟨c, Kq, hc, hKq, hQuality⟩ := exists_qualityLoss_deletionArmGood
  let spread := confinementTimeCap c Kq
  have hSpread : 0 < spread := confinementTimeCap_pos hc Kq
  refine ⟨min (spread / 2) 1, lt_min (half_pos hSpread) one_pos, ?_⟩
  intro t₀ ht
  have ht₀ := ht.1
  have htSpread : 2 * t₀ ≤ spread := by linarith only [(lt_min_iff.mp ht.2).1]
  have htOne : t₀ ≤ 1 := (lt_min_iff.mp ht.2).2.le
  obtain ⟨lower, hLower₀, hLower⟩ := OpenArmWholePeriodStitch.exists_uniform_warmTransportPermittedRouteLower
    (a := t₀ / (8 * Real.pi)) (b₀ := 2 * t₀) (η := 1 / 2) (by positivity) (by positivity) (by norm_num)
  refine ⟨lower, hLower₀, ?_⟩
  intro rMin rMax βMin βMax hrMin hrMax hβMin hβMax K countMax
  have hrMax₀ := hrMin.trans_le hrMax
  let timeMax := armDuration βMax K
  let CMax := (countMax : ℝ) * ((2 * halfPieces K : ℕ) : ℝ)
  let D := (timeMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
    (timeMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
    ((K : ℝ) * (((K : ℝ) + 1 / 2) * βMax + 1)) * (6 * (Real.sqrt (2 * Real.pi * (βMin / 2)))⁻¹) ^ 3 +
    (CMax * (timeMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3)
  let d₀ := diluteThreshold βMin (βMin / 2) rMax
  have hd₀ : 0 < d₀ := diluteThreshold_pos hβMin (by positivity) hrMax₀
  obtain ⟨d₁, hd₁, hSmall⟩ := small_positive_rpow (p := 1 / 4) (C := D) (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨d₂, hd₂, hBuffer⟩ := small_positive_rpow (p := 1 / 4) (C := 4) (ε := βMin / 2) (by norm_num) (by positivity)
  obtain ⟨d₃, hd₃, hRangeRoom⟩ := small_positive_rpow (p := 4 / 5) (C := 3) (ε := 2 * rMin) (by norm_num) (by positivity)
  let uMax := min (1 / 4) (min d₀ (min d₁ (min d₂ d₃)))
  have huMax : 0 < uMax := lt_min (by norm_num) (lt_min hd₀ (lt_min hd₁ (lt_min hd₂ hd₃)))
  refine ⟨uMax, huMax, 44 * rMax, by positivity, ?_⟩
  intro b T v k cap visitors r u hr hβ hk _ hVisitorMax hu hRange hSide hTimeLow hTimeHigh N hN hWidth
    s hExt hArm hArmTime hHalf fill n all
  let β := T.val⁻¹
  let time := armDuration β k
  have hβ₀ := hβMin.trans_le hβ.1
  have htime := armDuration_pos hβ₀ k
  have hr₀ := hrMin.trans_le hr.1
  have hTimeMax : time ≤ timeMax := by
    have hkR : (k : ℝ) ≤ K := by exact_mod_cast hk
    rw [show time = ((k : ℝ) + 1 / 2) * β from armDuration_eq β k,
      show timeMax = ((K : ℝ) + 1 / 2) * βMax from armDuration_eq βMax K]
    exact mul_le_mul (add_le_add hkR le_rfl) hβ.2 hβ₀.le (by positivity)
  have hCMax : (visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ) ≤ CMax := by
    have hkP : halfPieces k ≤ halfPieces K := by unfold halfPieces; omega
    have hVk : (visitors : ℝ) ≤ countMax := by exact_mod_cast hVisitorMax
    have hk' : ((2 * halfPieces k : ℕ) : ℝ) ≤ ((2 * halfPieces K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hkP
    exact mul_le_mul hVk hk' (by positivity) (by positivity)
  obtain ⟨hu₁, hu₀, huD, huB, huR⟩ : u < 1 / 4 ∧ u < d₀ ∧ u < d₁ ∧ u < d₂ ∧ u < d₃ := by
    simpa only [uMax, lt_min_iff] using hu.2
  have huOne : u ≤ 1 := hu₁.le.trans (by norm_num)
  have hBox : 22 * r ≤ b.side.val / 2 := by linarith only [hSide, hr.2]
  have hBuffer' : 4 * u ^ (1 / 4 : ℝ) < β / 2 :=
    (hBuffer u ⟨hu.1,huB⟩).trans_le (div_le_div_of_nonneg_right hβ.1 (by norm_num))
  have hRoom : 3 * u ^ (4 / 5 : ℝ) ≤ 2 * r :=
    (hRangeRoom u ⟨hu.1,huR⟩).le.trans (mul_le_mul_of_nonneg_left hr.1 (by norm_num))
  have hHalfTime : β / 2 ≤ time := by
    rw [show time = ((halfPieces k : ℕ) : ℝ) * (β / 2) from rfl]
    have hk₀ : (1 : ℝ) ≤ (halfPieces k : ℕ) := by exact_mod_cast (halfPieces_pos k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₀ (by positivity : 0 ≤ β / 2)
  have hThreshold : u < diluteThreshold β time r := hu₀.trans_le
    (diluteThreshold_le_of_intervals hβMin hβ.1 (by positivity : 0 < βMin / 2)
      ((div_le_div_of_nonneg_right hβ.1 (by norm_num)).trans hHalfTime) hr₀ hr.2)
  have hScales := diluteTimeBounds_of_lt_threshold hβ₀ htime hr₀ hu.1 hThreshold
  have hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < u ^ (1 / 16 : ℝ) := by
    linarith only [hRange, hScales.pin_gap, Real.rpow_nonneg hu.1.le (1 / 16 : ℝ)]
  have hCap : u ^ (1 / 4 : ℝ) ≤ time / 4 := by
    apply (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).mpr
    rw [mul_comm]
    exact hBuffer'.le.trans hHalfTime
  have hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4 := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hu.1 huOne (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [Real.rpow_one] at hp
    rw [show (7 / 4 : ℝ) = 1 / 4 + 3 / 2 by norm_num, Real.rpow_add hu.1]
    exact (mul_le_mul_of_nonneg_left (hp.trans hu₁.le) (Real.rpow_nonneg hu.1.le _)).trans_eq (by ring)
  have hD := diluteLossCoefficient_le_of_intervals htime.le hTimeMax hβMin hβ hk (by positivity) hCMax
  have hTimeSpread : time ≤ spread * r ^ 2 :=
    hTimeHigh.trans (mul_le_mul_of_nonneg_right htSpread (sq_nonneg r))
  let quality := qualityLoss c Kq time β spread k u
  have hLoss : quality + DeletionArmBathGeometry.bathLoss (β / 2) ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
    have hD' : diluteLossCoefficient time β k ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) * u ^ (1 / 4 : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hu.1.le _)).trans (hSmall u ⟨hu.1,huD⟩).le
    have hConf := confinement_loss_le_quarter hKq (confinementTimeCap_pos hc Kq) (le_refl spread)
    calc
      _ ≤ quality + DeletionArmBathGeometry.bathLoss time ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u :=
        add_le_add le_rfl (bathLoss_le_of_time_le hHalfTime (by positivity) hu.1.le)
      _ ≤ _ := (qualityLoss_add_bathLoss_le htime.le hβ₀ (by positivity) hu.1 huOne k).trans (by
        refine (add_le_add hConf (ENNReal.ofReal_le_ofReal hD')).trans_eq ?_
        rw [← ofReal_quarter, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  have hNative : s.armDuration.val = time := by
    rw [hArmTime]
    change wholePeriodSegmentDuration T k / 2 = armDuration T.val⁻¹ k
    unfold wholePeriodSegmentDuration armDuration
    ring
  have hH : s.halfTime.val = β / 2 := hHalf
  have hSize : time ≤ b.side.val ^ 2 := by
    have hR₂ := pow_le_pow_left₀ hr₀.le (show r ≤ b.side.val by linarith only [hBox, hr₀]) 2
    have hWide : (2 * r) ^ 2 ≤ b.side.val ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hBox, hr₀]
    exact hTimeHigh.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr htOne) (sq_nonneg r), hR₂, hWide])
  have hBudget : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 - (quality + s.openRootUnaryBathLoss u visitors) := by
    unfold OpenArmWholePeriodStitch.openRootUnaryBathLoss
    rw [hH]
    have h := shifted_pair_factor_fraction_le (show 0 ≤ (1 / 2 : ℝ) by norm_num) hLoss
    simpa only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using h
  apply hLower b k s v r u (u ^ (1 / 16 : ℝ)) cap visitors fill (hNative.symm ▸ hTimeLow) (hNative.symm ▸ hTimeHigh)
    (hNative.symm ▸ hSize) hBox hu.1 huOne
    (by linarith only [hH, hBuffer', Real.rpow_nonneg hu.1.le (1 / 4 : ℝ)]) (hNative.symm ▸ hCap)
    hFine (hNative.symm ▸ hScales.coarse_drift) (hNative.symm ▸ hScales.fine_drift) hRange
    (by linarith only [hRoom,hRange,hr₀]) (by linarith only [hRoom,hRange]) hGap quality ?_ hBudget hN hWidth all
  rw [hNative, hH, show 2 * (β / 2) = β by ring]
  exact hQuality hβ₀ hr₀ hu.1 hSpread (confinementRange_pos v).le hRange k le_rfl hTimeSpread hThreshold

/-- The fitted lower coefficient is fixed at the chosen duration scale and
applies on every rounded mesh in the manuscript's ordered limits. -/
theorem exists_eventually_roundedWarmHeldRouteLower
    (v : Interaction) (density : ℕ → ℝ) (temp : ℕ → Temperature) (hρ : ∀ i, 0 < density i)
    (hρ₀ : Tendsto density atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (temp i).val / idealTemperature (density i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∃ lower > (0 : ℝ),
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (density i),
        let b := scaledBox (hρ i) box
        let T := densityDilationTemperature (hρ i) (temp i)
        let β := scaledInverseTemperature (density i) (temp i)
        let v := v.densityDilation (hρ i)
        ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
          let r := torusMeshWidth b.side mesh.siteCount
          let k := ⌊t₀ * r ^ 2 / β⌋₊
          let cap := ⌊r ^ 10⌋₊
          WarmTransportHeldRouteLowerBound b T k v r v.scatteringLength cap cap mesh.siteCount lower := by
  obtain ⟨tMax, hMax, hIntervals⟩ := exists_warmTransportHeldRouteLowerBound_of_intervals
  refine ⟨tMax, hMax, ?_⟩
  intro t₀ ht
  obtain ⟨lower, hLower, hScale⟩ := hIntervals t₀ ht
  refine ⟨lower, hLower, ?_⟩
  let β₀ := (idealTemperature 1 * θ)⁻¹
  let βMin := β₀ / 2
  let βMax := 2 * β₀
  let T (i : ℕ) := densityDilationTemperature (hρ i) (temp i)
  let V (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (V i).scatteringLength
  have hβ₀ : 0 < β₀ := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := half_pos hβ₀
  have hβMax : β₀ < βMax := by dsimp [βMax]; linarith only [hβ₀]
  have hβMin' : βMin < β₀ := by dsimp [βMin]; linarith only [hβ₀]
  have hTemp := (tendsto_inverseTemperatures_of_reducedTemperature density temp hρ hθ hWarm).1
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
  obtain ⟨uMax, huMax, LMin, _, hFit⟩ :=
    hScale hNominal₀ hRMax hβMin (hβMin'.trans hβMax).le K countMax
  filter_upwards [hTemp.eventually_const_lt hβMin', hTemp.eventually_lt_const hβMax,
    huLim.eventually_lt_const huMax, eventually_confinementRange_densityDilation_le v density hρ hρ₀]
    with i hβLo hβHi huHi hRange
  have hSide : Tendsto (fun box ↦ (scaledBox (hρ i) box).side.val) (thermodynamic (density i)) atTop :=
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
      rw [show β = scaledInverseTemperature (density i) (temp i) from rfl, scaledInverseTemperature_eq_reducedTemperature (hρ i),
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
  exact hFit b (T i) (V i) k cap cap r (u i) hr hβBounds hk hCap hCap
    ⟨Interaction.scatteringLength_pos _, huHi⟩ hRange hLarge hArm.1 hTimeHigh (mesh.siteCount_pos hBase) rfl

end
end BoseEinstein

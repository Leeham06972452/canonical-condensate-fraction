import BoseEinstein.WarmTransportEndpointFlatnessVariableScale
import BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean
import BoseEinstein.CanonicalSubperiodTerminalEndpointBudgets

/-! Scalar budgets for the whole-period warm terminal profile. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment MarkedSegment.WholePeriodBath OAI.HardSphere
open scoped ENNReal Topology Classical

open private small_positive_rpow diluteThreshold_le_of_intervals diluteLossCoefficient_le_of_intervals
  bathLoss_le_of_time_le from BoseEinstein.OpenArmWholePeriodCanonicalHalfMassScales
open private endpointFraction_of_smallConfinement from BoseEinstein.CanonicalSubperiodTerminalEndpointBudgets
open private terminalWindingRemainder_le_of_time_le from BoseEinstein.DeletionTransportSubperiodRouteBathScales

noncomputable section

/-- The measured profile estimate on every site and cell of a fixed
terminal subdivision. The density divisor is kept arbitrary and positive. -/
def WarmTerminalProfileBound
    (b : Box) (τ : Temperature) (k : ℕ) (v : Interaction) (r u : ℝ) (cap visitors m n : ℕ)
    (w C : ℝ) : Prop :=
  ∀ (α q ρ : ℝ), 0 < q → q ≤ 1 → 0 < ρ →
    ∀ (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n),
      let U := torusTerminalCube b.side site w sub
      let home := torusMeshCell b.side site
      ∀ᵐ z ∂wholePeriodCanonicalRemainderReference b τ k v α, ∀ x ∈ U,
        warmTransportTerminalDensity b τ k v r u (u ^ (1 / 16 : ℝ)) cap visitors q home ρ (z, x) ≤
          C * warmTransportTerminalMean b τ k v r u (u ^ (1 / 16 : ℝ)) cap visitors q home U ρ z

private theorem shifted_pair_factor_fraction_le {s : ℝ} (hs : 0 ≤ s)
    {loss : ℝ≥0∞} (hLoss : loss ≤ ENNReal.ofReal s) :
    ENNReal.ofReal (1 - s) ≤ 1 - loss := by
  rw [ENNReal.ofReal_sub _ hs, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hLoss 1

set_option maxHeartbeats 2400000 in
/-- On compact positive width and temperature bands, all losses in the
actual warm endpoint profile fit an arbitrary tolerance. The terminal
subdivision uses the manuscript width band, and the clock is native. -/
theorem exists_warmTerminalProfileBound_of_intervals {ε : ℝ} (hε : 0 < ε) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax,
      ∀ {rMin rMax βMin βMax : ℝ},
        0 < rMin → rMin ≤ rMax → 0 < βMin → βMin ≤ βMax → ∀ (K countMax : ℕ),
          ∃ uMax > (0 : ℝ), ∃ LMin > (0 : ℝ),
            ∀ (b : Box) (τ : Temperature) (v : Interaction) (k cap visitors : ℕ) (r u : ℝ),
              r ∈ Icc rMin rMax → τ.val⁻¹ ∈ Icc βMin βMax → k ≤ K →
              cap ≤ countMax → visitors ≤ countMax →
              u ∈ Ioo 0 uMax → confinementRange v ≤ u ^ (4 / 5 : ℝ) → LMin ≤ b.side.val →
              (t₀ / (8 * Real.pi)) * r ^ 2 ≤ armDuration τ.val⁻¹ k →
              armDuration τ.val⁻¹ k ≤ 2 * t₀ * r ^ 2 →
              ∀ {m n : ℕ}, 0 < m → 0 < n → r = torusMeshWidth b.side m →
              let w := t₀ ^ (1 / 4 : ℝ)
              let a := torusTerminalCubeWidth b.side m n w
              t₀ ^ 2 * r / 4 ≤ a → 2 * a ≤ t₀ ^ 2 * r →
              WarmTerminalProfileBound b τ k v r u cap visitors m n w (1 + ε) := by
  obtain ⟨c,M,hc,hM,hQuality⟩ := exists_qualityLoss_deletionArmGood
  obtain ⟨s,hs,hsHalf,hProfile⟩ := exists_terminalEndpointProfileTolerance hε
  let conf := c / ((2 / s) * (M.toReal + 1))
  let tMax := min (s / (8 * Real.pi)) (min (conf / 2) ((1 / 8 : ℝ) ^ 4))
  have hConf₀ : 0 < conf := by dsimp only [conf]; positivity
  have htMax : 0 < tMax := lt_min (by positivity) (lt_min (div_pos hConf₀ (by norm_num)) (by positivity))
  refine ⟨tMax,htMax,?_⟩
  intro t₀ ht rMin rMax βMin βMax hrMin hrMax hβMin hβMax K countMax
  let spread := 2 * t₀
  have hSpread : 0 < spread := mul_pos (by norm_num) ht.1
  have hSmallTime : t₀ < s / (8 * Real.pi) ∧ t₀ < conf / 2 ∧ t₀ < (1 / 8 : ℝ) ^ 4 := by
    simpa only [tMax, lt_min_iff] using ht.2
  have hOsc : 8 * Real.pi * t₀ ≤ s := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp hSmallTime.1
    exact (by simpa only [mul_comm t₀] using h.le)
  have hConf := endpointFraction_of_smallConfinement hM hs hSpread
    (by
      have h := ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hSmallTime.2.1).le
      simpa only [spread, mul_comm t₀] using h)
  have hw₀ : 0 ≤ t₀ ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 8 := by
    have hP := Real.rpow_lt_rpow ht.1.le hSmallTime.2.2 (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hP
    norm_num at hP
    exact hP
  have hrMax₀ := hrMin.trans_le hrMax
  have hβMax₀ := hβMin.trans_le hβMax
  let timeMax := armDuration βMax K
  have hTimeMax : 0 < timeMax := armDuration_pos hβMax₀ K
  let CMax := (countMax : ℝ) * ((2 * halfPieces K : ℕ) : ℝ)
  let D := (timeMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
    (timeMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
    ((K : ℝ) * (((K : ℝ) + 1 / 2) * βMax + 1)) *
      (6 * (Real.sqrt (2 * Real.pi * (βMin / 2)))⁻¹) ^ 3 +
    (CMax * (timeMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3)
  let d₀ := diluteThreshold βMin (βMin / 2) rMax
  have hd₀ := diluteThreshold_pos hβMin (show 0 < βMin / 2 by positivity) hrMax₀
  let E := ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi) / (t₀ ^ 2 * rMin / 4) ^ 3
  obtain ⟨d₁,hd₁,hSmall⟩ := small_positive_rpow (p := 1 / 4) (C := D) (ε := s / 2)
    (by norm_num) (by positivity)
  obtain ⟨d₂,hd₂,hBuffer⟩ := small_positive_rpow (p := 1 / 4) (C := 4) (ε := βMin / 2)
    (by norm_num) (by positivity)
  obtain ⟨d₃,hd₃,hRangeRoom⟩ := small_positive_rpow (p := 4 / 5) (C := 3) (ε := 2 * rMin)
    (by norm_num) (by positivity)
  obtain ⟨d₄,hd₄,hExclusion⟩ := small_positive_rpow (p := 3 / 16) (C := E) (ε := s)
    (by norm_num) hs
  obtain ⟨d₅,hd₅,hClearRoom⟩ := small_positive_rpow (p := 1 / 16) (C := 1) (ε := rMin)
    (by norm_num) hrMin
  let uMax := min (1 / 4) (min d₀ (min d₁ (min d₂ (min d₃ (min d₄ d₅)))))
  have huMax : 0 < uMax := lt_min (by norm_num)
    (lt_min hd₀ (lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (lt_min hd₄ hd₅)))))
  have hWlim := tendsto_deletionTerminalWindingRemainder (fun L : SideLength ↦ L)
    (F := Filter.comap (Subtype.val : SideLength → ℝ) atTop) tendsto_comap hTimeMax
  have hW := hWlim.eventually_lt_const hs
  rw [Filter.eventually_comap] at hW
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hW
  let LMin := max (max 1 L₀) (44 * rMax)
  have hLMin : 0 < LMin := one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨uMax,huMax,LMin,hLMin,?_⟩
  intro b τ v k cap visitors r u hr hβ hk hCapMax hVisitorMax hu hRange hSide hTimeLow hTimeHigh
    m n hm hn hWidth w a ha₀ ha₁
  let β := τ.val⁻¹
  let t := armDuration β k
  let H := (wholePeriodCanonicalHalfTime τ).val
  have hH : H = β / 2 := rfl
  have hPeriod : 2 * (wholePeriodCanonicalHalfTime τ).val = β := by
    change 2 * (β / 2) = β
    ring
  have htEq : wholePeriodSegmentDuration τ k / 2 = t := by
    dsimp only [t, β, armDuration, wholePeriodSegmentDuration]
    ring
  have hβ₀ := hβMin.trans_le hβ.1
  have ht₀ := armDuration_pos hβ₀ k
  have hr₀ := hrMin.trans_le hr.1
  have htMax' : t ≤ timeMax := by
    have hkR : (k : ℝ) ≤ K := by exact_mod_cast hk
    rw [show t = ((k : ℝ) + 1 / 2) * β from armDuration_eq β k,
      show timeMax = ((K : ℝ) + 1 / 2) * βMax from armDuration_eq βMax K]
    exact mul_le_mul (add_le_add hkR le_rfl) hβ.2 hβ₀.le (by positivity)
  have hkP : halfPieces k ≤ halfPieces K := by unfold halfPieces; omega
  have hCMax : (visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ) ≤ CMax := by
    have hv : (visitors : ℝ) ≤ countMax := by exact_mod_cast hVisitorMax
    have hk' : ((2 * halfPieces k : ℕ) : ℝ) ≤ ((2 * halfPieces K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hkP
    exact mul_le_mul hv hk' (by positivity) (by positivity)
  have hSmallU : u < 1 / 4 ∧ u < d₀ ∧ u < d₁ ∧ u < d₂ ∧ u < d₃ ∧ u < d₄ ∧ u < d₅ := by
    simpa only [uMax, lt_min_iff] using hu.2
  obtain ⟨hu₁,hu₀,huD,huB,huR,huE,huS⟩ := hSmallU
  have huOne : u ≤ 1 := hu₁.le.trans (by norm_num)
  have hBox : 22 * r ≤ b.side.val / 2 := by
    have hb := (le_max_right (max 1 L₀) (44 * rMax)).trans hSide
    linarith only [hb,hr.2]
  have hBuffer' : 4 * u ^ (1 / 4 : ℝ) < H := (hBuffer u ⟨hu.1,huB⟩).trans_le
    (by rw [hH]; exact div_le_div_of_nonneg_right hβ.1 (by norm_num))
  have hRoom : 3 * u ^ (4 / 5 : ℝ) ≤ 2 * r :=
    (hRangeRoom u ⟨hu.1,huR⟩).le.trans (mul_le_mul_of_nonneg_left hr.1 (by norm_num))
  have hHT : H ≤ t := by
    rw [hH, show t = ((halfPieces k : ℕ) : ℝ) * (β / 2) from rfl]
    have hp : (1 : ℝ) ≤ (halfPieces k : ℕ) := by exact_mod_cast (halfPieces_pos k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ β / 2)
  have hThreshold : u < diluteThreshold β t r := hu₀.trans_le
    (diluteThreshold_le_of_intervals hβMin hβ.1 (by positivity : 0 < βMin / 2)
      ((div_le_div_of_nonneg_right hβ.1 (by norm_num)).trans (hH ▸ hHT)) hr₀ hr.2)
  have hScales := diluteTimeBounds_of_lt_threshold hβ₀ ht₀ hr₀ hu.1 hThreshold
  have hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < u ^ (1 / 16 : ℝ) := by
    linarith only [hRange, hScales.pin_gap, Real.rpow_nonneg hu.1.le (1 / 16 : ℝ)]
  have hCap : u ^ (1 / 4 : ℝ) ≤ t / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [mul_comm]
    exact hBuffer'.le.trans hHT
  have hBufferSmall : u ^ (1 / 4 : ℝ) < H := by
    linarith only [hBuffer', Real.rpow_nonneg hu.1.le (1 / 4 : ℝ)]
  have hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4 := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hu.1 huOne (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [Real.rpow_one] at hp
    rw [show (7 / 4 : ℝ) = 1 / 4 + 3 / 2 by norm_num, Real.rpow_add hu.1]
    exact (mul_le_mul_of_nonneg_left (hp.trans hu₁.le) (Real.rpow_nonneg hu.1.le _)).trans_eq (by ring)
  have hD : diluteLossCoefficient t β k ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) ≤ D :=
    diluteLossCoefficient_le_of_intervals ht₀.le htMax' hβMin hβ hk (by positivity) hCMax
  let quality := qualityLoss c M t β spread k u
  let f := 1 - s
  have hf : 0 < f := by dsimp only [f]; linarith only [hsHalf]
  have hLoss : quality +
      DeletionArmBathGeometry.bathLoss H ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u ≤
      ENNReal.ofReal s := by
    have hD' : diluteLossCoefficient t β k ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) * u ^ (1 / 4 : ℝ) ≤ s / 2 :=
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hu.1.le _)).trans (hSmall u ⟨hu.1,huD⟩).le
    calc
      _ ≤ quality + DeletionArmBathGeometry.bathLoss t ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u :=
        add_le_add le_rfl (bathLoss_le_of_time_le hHT (by positivity) hu.1.le)
      _ ≤ _ := (qualityLoss_add_bathLoss_le ht₀.le hβ₀ (by positivity) hu.1 huOne k).trans (by
        refine (add_le_add hConf (ENNReal.ofReal_le_ofReal hD')).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring)
  have hW' : deletionTerminalWindingRemainder b.side timeMax < s :=
    hL₀ _ ((le_max_right (1 : ℝ) L₀).trans ((le_max_left _ _).trans hSide)) b.side rfl
  have hW'' : deletionTerminalWindingRemainder b.side t ≤ s :=
    (terminalWindingRemainder_le_of_time_le _ ht₀ htMax').trans hW'.le
  let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3) / a ^ 3
  have hδ : δ ≤ s := by
    have hA : t₀ ^ 2 * rMin / 4 ≤ a :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 (sq_nonneg _)) (by norm_num)).trans ha₀
    have hA₀ : 0 < t₀ ^ 2 * rMin / 4 := div_pos (mul_pos (pow_pos ht.1 _) hrMin) (by norm_num)
    have hCount : ((4 * visitors + cap : ℕ) : ℝ) ≤ ((5 * countMax : ℕ) : ℝ) := by
      have hx : 4 * visitors + cap ≤ 5 * countMax := by omega
      exact_mod_cast hx
    have hδE : δ ≤ E * u ^ (3 / 16 : ℝ) := by
      unfold δ E
      rw [← Real.rpow_natCast (u ^ (1 / 16 : ℝ)), ← Real.rpow_mul hu.1.le]
      rw [show (1 / 16 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 16 by norm_num]
      have hMul : ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi * u ^ (3 / 16 : ℝ)) /
          (t₀ ^ 2 * rMin / 4) ^ 3 =
          ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi) / (t₀ ^ 2 * rMin / 4) ^ 3 * u ^ (3 / 16 : ℝ) := by ring
      rw [← hMul]
      have hNum : 0 ≤ 4 * Real.pi * u ^ (3 / 16 : ℝ) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _)
      gcongr
    exact hδE.trans (hExclusion u ⟨hu.1,huE⟩).le
  have hClear : u ^ (1 / 16 : ℝ) ≤ r := by
    have h := (hClearRoom u ⟨hu.1,huS⟩).le
    rw [one_mul] at h
    exact h.trans hr.1
  have hOsc₀ : 0 ≤ 8 * Real.pi * t₀ := mul_nonneg (by positivity) ht.1.le
  have hWCost := hProfile (8 * Real.pi * t₀) (deletionTerminalWindingRemainder b.side t) f δ
    hOsc₀ hOsc (deletionTerminalWindingRemainder_nonneg _ ht₀) hW''
    le_rfl hδ
  have hVariation : r * (2 * a) ≤ (8 * Real.pi * t₀) * t := by
    calc
      _ ≤ r * (t₀ ^ 2 * r) := mul_le_mul_of_nonneg_left ha₁ hr₀.le
      _ = (8 * Real.pi * t₀) * ((t₀ / (8 * Real.pi)) * r ^ 2) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTimeLow hOsc₀
  intro α q ρ hq hq₁ hρ site sub
  have hF := ae_warmTransportTerminalDensity_le_cubeMean_of_quality_variation b τ k v r u
    (u ^ (1 / 16 : ℝ)) cap visitors α hm hn site sub hw₀ (hw.trans (by norm_num)) (osc := 8 * Real.pi * t₀)
    (Real.rpow_nonneg hu.1.le _) hWidth hClear (fun _ ↦ f) (fun _ ↦ hf) hq hq₁ hρ quality hBox
    (by rw [htEq]; exact hVariation) (hδ.trans_lt (hsHalf.trans (by norm_num))) hu.1 huOne
    hBufferSmall (by rw [htEq]; exact hCap) hFine (by rw [htEq]; exact hScales.coarse_drift)
    (by rw [htEq]; exact hScales.fine_drift) hRange (by linarith only [hRoom,hRange,hr₀])
    (by linarith only [hRoom,hRange]) hGap
    (by
      rw [htEq,hPeriod]
      exact hQuality hβ₀ hr₀ hu.1 hSpread (confinementRange_pos v).le hRange k le_rfl hTimeHigh hThreshold)
    (fun _ ↦ shifted_pair_factor_fraction_le hs.le hLoss)
  filter_upwards [hF] with z hz
  intro x hx
  have hNonneg : 0 ≤ warmTransportTerminalMean b τ k v r u (u ^ (1 / 16 : ℝ)) cap visitors
      q (torusMeshCell b.side site) (torusTerminalCube b.side site w sub) ρ z :=
    integral_nonneg (fun y ↦ div_nonneg ENNReal.toReal_nonneg hρ.le)
  exact (hz x hx).trans (mul_le_mul_of_nonneg_right (by rw [htEq]; exact hWCost.2) hNonneg)

end
end BoseEinstein

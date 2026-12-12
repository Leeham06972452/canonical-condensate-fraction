import BoseEinstein.OpenArmWholePeriodCanonicalUniformQuality
import BoseEinstein.DeletionTransportSubperiodRouteBathScales

/-! Uniform scalar bounds for the whole-period unary and crossed-edge laws. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment MarkedSegment.WholePeriodBath OAI.HardSphere
open scoped ENNReal Topology

open private confinement_loss_le_quarter ofReal_quarter ofReal_half binMomentConstant_nonneg
  from BoseEinstein.WholePeriodFreezeLossBudget
open private terminalWindingRemainder_le_of_time_le
  from BoseEinstein.DeletionTransportSubperiodRouteBathScales

noncomputable section

private theorem small_positive_rpow {p C ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ d > 0, ∀ u ∈ Ioo (0 : ℝ) d, C * u ^ p < ε := by
  let f (u : ℝ) := C * u ^ p
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h
    simpa only [f, mul_zero] using h.const_mul C
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_lt_const hε)
  refine ⟨d,hd,fun u hu ↦ hball ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hu.1] using hu.2

private theorem diluteThreshold_le_of_intervals
    {β₀ β t₀ t r₀ r : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hr : 0 < r) (hr₀ : r ≤ r₀) :
    diluteThreshold β₀ t₀ r₀ ≤ diluteThreshold β t r := by
  have hr₀' := hr.trans_le hr₀
  unfold diluteThreshold
  apply min_le_min le_rfl
  apply min_le_min (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hβ (by norm_num)) (by norm_num))
  apply min_le_min _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 120 * r₀)).trans
    (div_le_div_of_nonneg_left (ht₀.trans_le ht).le (by positivity) (mul_le_mul_of_nonneg_left hr₀ (by norm_num)))

private theorem bathLoss_le_of_time_le {t T C u : ℝ} (ht : t ≤ T) (hC : 0 ≤ C) (hu : 0 ≤ u) :
    DeletionArmBathGeometry.bathLoss t C u ≤ DeletionArmBathGeometry.bathLoss T C u := by
  unfold DeletionArmBathGeometry.bathLoss
  gcongr

private theorem diluteLossCoefficient_le_of_intervals {t tMax β βMin βMax C CMax : ℝ}
    {k K : ℕ} (ht : 0 ≤ t) (htMax : t ≤ tMax)
    (hβMin : 0 < βMin) (hβ : β ∈ Icc βMin βMax)
    (hk : k ≤ K) (hC : 0 ≤ C) (hCM : C ≤ CMax) :
    diluteLossCoefficient t β k C ≤
      (tMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
      (tMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
      ((K : ℝ) * (((K : ℝ) + 1 / 2) * βMax + 1)) *
        (6 * (Real.sqrt (2 * Real.pi * (βMin / 2)))⁻¹) ^ 3 +
      (CMax * (tMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) := by
  have h₈ := binMomentConstant_nonneg 8
  have h₃₂ := binMomentConstant_nonneg 32
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hβ₀ := hβMin.trans_le hβ.1
  have hβMax := hβ₀.trans_le hβ.2
  have htMax₀ := ht.trans htMax
  have hCM₀ := hC.trans hCM
  have hRoot : 0 < Real.sqrt (2 * Real.pi * (βMin / 2)) := by positivity
  have hSqrt : Real.sqrt (2 * Real.pi * (βMin / 2)) ≤ Real.sqrt (2 * Real.pi * (β / 2)) := by
    apply Real.sqrt_le_sqrt
    gcongr
    exact hβ.1
  have hInv := inv_anti₀ hRoot hSqrt
  have h₁ : 0 ≤ t + 1 := by positivity
  have h₂ : 0 ≤ tMax + 1 := by positivity
  unfold diluteLossCoefficient
  gcongr
  exact hβ.2

private theorem windingHalf_le_of_small {W : ℝ} (hW : W ≤ 5 / 4) {loss : ℝ≥0∞}
    (hLoss : loss ≤ ENNReal.ofReal (3 / 8 : ℝ)) :
    ENNReal.ofReal W * (2 : ℝ≥0∞)⁻¹ ≤ 1 - loss := by
  have hTwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by rw [ofReal_half, one_div]
  calc
    _ ≤ ENNReal.ofReal (5 / 4 : ℝ) * (2 : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hW) bot_le
    _ = 1 - ENNReal.ofReal (3 / 8 : ℝ) := by
      rw [hTwo, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    _ ≤ _ := tsub_le_tsub_left hLoss 1

set_option maxHeartbeats 1800000 in
/-- One confinement spread works across all compact positive width and
period ranges. Then a uniform small-diluteness and large-box choice yields
the actual crossed-edge mean with arbitrary positive error. -/
theorem exists_wholePeriodCanonicalSupportedMean_of_intervals :
    ∃ spread > (0 : ℝ),
      ∀ {rMin rMax βMin βMax ε : ℝ},
        0 < rMin → rMin ≤ rMax → 0 < βMin → βMin ≤ βMax → 0 < ε → ∀ (K visitorMax : ℕ),
      ∃ uMax > (0 : ℝ), ∃ LMin > (0 : ℝ),
        ∀ (b : Box) (τ : Temperature) (v : Interaction) (k cap visitors : ℕ) (r u : ℝ),
          r ∈ Icc rMin rMax → τ.val⁻¹ ∈ Icc βMin βMax → k ≤ K → visitors ≤ visitorMax →
          u ∈ Ioo 0 uMax → confinementRange v ≤ u ^ (4 / 5 : ℝ) → LMin ≤ b.side.val →
          armDuration τ.val⁻¹ k ≤ spread * r ^ 2 →
          ∀ x y : Torus b.side,
            WholePeriodCanonicalSupportedMean b τ k v r u (u ^ (1 / 16 : ℝ)) cap visitors ε x y := by
  obtain ⟨c,M,hc,hM,hQuality⟩ := exists_qualityLoss_deletionArmGood
  let spread := confinementTimeCap c M
  refine ⟨spread, confinementTimeCap_pos hc M, ?_⟩
  intro rMin rMax βMin βMax ε hrMin hrMax hβMin hβMax hε K visitorMax
  have hrMax₀ := hrMin.trans_le hrMax
  have hβMax₀ := hβMin.trans_le hβMax
  let tMax := armDuration βMax K
  have htMax : 0 < tMax := armDuration_pos hβMax₀ K
  let CMax := (visitorMax : ℝ) * ((2 * halfPieces K : ℕ) : ℝ)
  let D := (tMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
      (tMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
      ((K : ℝ) * (((K : ℝ) + 1 / 2) * βMax + 1)) *
        (6 * (Real.sqrt (2 * Real.pi * (βMin / 2)))⁻¹) ^ 3 +
      (CMax * (tMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3)
  let E := 2 * (((2 * halfPieces K : ℕ) : ℝ) ^ 2 * (βMax / 2 + 1)) *
      (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3
  let d₀ := diluteThreshold βMin (βMin / 2) rMax
  have hd₀ : 0 < d₀ := diluteThreshold_pos hβMin (by positivity) hrMax₀
  obtain ⟨d₁,hd₁,hSmall⟩ := small_positive_rpow (p := 1 / 4) (C := D) (ε := 1 / 8)
    (by norm_num) (by norm_num)
  obtain ⟨d₂,hd₂,hBuffer⟩ := small_positive_rpow (p := 1 / 4) (C := 4) (ε := βMin / 2)
    (by norm_num) (by positivity)
  obtain ⟨d₃,hd₃,hRangeRoom⟩ := small_positive_rpow (p := 4 / 5) (C := 3) (ε := 2 * rMin)
    (by norm_num) (by positivity)
  obtain ⟨d₄,hd₄,hEdge⟩ := small_positive_rpow (p := 11 / 40) (C := E) (ε := ε) (by norm_num) hε
  let uMax := min (1 / 4) (min d₀ (min d₁ (min d₂ (min d₃ d₄))))
  have huMax : 0 < uMax := lt_min (by norm_num) (lt_min hd₀ (lt_min hd₁ (lt_min hd₂ (lt_min hd₃ hd₄))))
  have hWlim := tendsto_deletionTerminalWindingFactor (fun L : SideLength ↦ L)
    (F := Filter.comap (Subtype.val : SideLength → ℝ) atTop)
    tendsto_comap htMax
  have hW := hWlim.eventually_lt_const (by norm_num : (1 : ℝ) < 5 / 4)
  rw [Filter.eventually_comap] at hW
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hW
  let LMin := max (max 1 L₀) (124 * rMax)
  have hLMin : 0 < LMin := one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨uMax,huMax,LMin,hLMin,?_⟩
  intro b τ v k cap visitors r u hr hβ hk hv hu hRange hSide hTime x y
  let β := τ.val⁻¹
  let t := armDuration β k
  let H := (wholePeriodCanonicalHalfTime τ).val
  have hH : H = β / 2 := rfl
  have hβ₀ : 0 < β := hβMin.trans_le hβ.1
  have ht : 0 < t := armDuration_pos hβ₀ k
  have hr₀ := hrMin.trans_le hr.1
  have hT : t ≤ tMax := by
    have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
    rw [show t = ((k : ℝ) + 1 / 2) * β from armDuration_eq β k,
      show tMax = ((K : ℝ) + 1 / 2) * βMax from armDuration_eq βMax K]
    exact mul_le_mul (add_le_add hk' le_rfl) hβ.2 hβ₀.le (by positivity)
  have hkPieces : halfPieces k ≤ halfPieces K := by unfold halfPieces; omega
  have hC : (visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ) ≤ CMax := by
    have hv' : (visitors : ℝ) ≤ visitorMax := by exact_mod_cast hv
    have hk' : ((2 * halfPieces k : ℕ) : ℝ) ≤ ((2 * halfPieces K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hkPieces
    exact mul_le_mul hv' hk' (by positivity) (by positivity)
  have hSmallU : u < 1 / 4 ∧ u < d₀ ∧ u < d₁ ∧ u < d₂ ∧ u < d₃ ∧ u < d₄ := by
    simpa only [uMax, lt_min_iff] using hu.2
  obtain ⟨hu₁,hu₀,huD,huB,huR,huE⟩ := hSmallU
  have huOne : u ≤ 1 := hu₁.le.trans (by norm_num)
  have hBox : 2 * (31 * r) ≤ b.side.val / 2 := by
    have h := (le_max_right (max 1 L₀) (124 * rMax)).trans hSide
    linarith only [h,hr.2]
  have hBuffer' : 4 * u ^ (1 / 4 : ℝ) < H := (hBuffer u ⟨hu.1,huB⟩).trans_le
    (by rw [hH]; exact div_le_div_of_nonneg_right hβ.1 (by norm_num))
  have hRoom : 3 * u ^ (4 / 5 : ℝ) ≤ 2 * r :=
    (hRangeRoom u ⟨hu.1,huR⟩).le.trans (mul_le_mul_of_nonneg_left hr.1 (by norm_num))
  have hHalfTime : β / 2 ≤ t := by
    rw [show t = ((halfPieces k : ℕ) : ℝ) * (β / 2) from rfl]
    have hk₀ : (1 : ℝ) ≤ (halfPieces k : ℕ) := by exact_mod_cast (halfPieces_pos k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₀ (by positivity : 0 ≤ β / 2)
  have hThreshold : u < diluteThreshold β t r := hu₀.trans_le
    (diluteThreshold_le_of_intervals hβMin hβ.1 (by positivity : 0 < βMin / 2)
      ((div_le_div_of_nonneg_right hβ.1 (by norm_num)).trans hHalfTime) hr₀ hr.2)
  have hD : diluteLossCoefficient t β k ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) ≤ D :=
    diluteLossCoefficient_le_of_intervals ht.le hT hβMin hβ hk (by positivity) hC
  have hLoss : qualityLoss c M t β spread k u +
      DeletionArmBathGeometry.bathLoss H ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u ≤
      ENNReal.ofReal (3 / 8 : ℝ) := by
    have hD' : diluteLossCoefficient t β k ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) * u ^ (1 / 4 : ℝ) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hu.1.le _)).trans (hSmall u ⟨hu.1,huD⟩).le
    have hConf := confinement_loss_le_quarter hM (confinementTimeCap_pos hc M) (le_refl spread)
    calc
      _ ≤ qualityLoss c M t β spread k u +
          DeletionArmBathGeometry.bathLoss t ((visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ)) u :=
        add_le_add le_rfl (bathLoss_le_of_time_le (by rwa [hH]) (by positivity) hu.1.le)
      _ ≤ _ := (qualityLoss_add_bathLoss_le ht.le hβ₀ (by positivity) hu.1 huOne k).trans (by
        refine (add_le_add hConf (ENNReal.ofReal_le_ofReal hD')).trans_eq ?_
        rw [← ofReal_quarter, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  have hW' : (1 + deletionTerminalWindingRemainder b.side tMax) ^ 3 < 5 / 4 :=
    hL₀ _ ((le_max_right (1 : ℝ) L₀).trans ((le_max_left _ _).trans hSide)) b.side rfl
  have hW'' : (1 + deletionTerminalWindingRemainder b.side t) ^ 3 ≤ 5 / 4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (deletionTerminalWindingRemainder_nonneg _ ht))
      (add_le_add le_rfl (terminalWindingRemainder_le_of_time_le _ ht hT)) 3).trans hW'.le
  have hBudget := windingHalf_le_of_small hW'' hLoss
  have hPeriod : 2 * (wholePeriodCanonicalHalfTime τ).val = β := by
    change 2 * (β / 2) = β
    ring
  have hHalfActual := wholePeriodCanonicalSupportedHalfMass_of_quality b τ k v r u (u ^ (1 / 16 : ℝ)) cap visitors x y
    hr₀ hu.1 hu₁.le (by linarith only [hBox,hr₀]) hBuffer'
    (by rw [hPeriod]; exact hThreshold)
    hRange hRoom le_rfl (qualityLoss c M t β spread k u)
    (by
      rw [hPeriod]
      exact hQuality hβ₀ hr₀ hu.1 (confinementTimeCap_pos hc M) (confinementRange_pos v).le hRange
        k (le_refl t) hTime hThreshold)
    (by rw [hPeriod]; exact hBudget)
  apply wholePeriodCanonicalSupportedMean_of_halfMass b τ k v r u _ cap visitors x y
    hBox hu.1 hu₁.le hBuffer' hRange le_rfl _ hHalfActual
  refine le_trans ?_ (hEdge u ⟨hu.1,huE⟩).le
  unfold wholePeriodCanonicalEdgeMean E
  rw [show (wholePeriodCanonicalHalfTime τ).val = β / 2 from hH]
  have hk' : ((2 * halfPieces k : ℕ) : ℝ) ≤ ((2 * halfPieces K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hkPieces
  gcongr
  · exact Real.rpow_nonneg hu.1.le _
  · exact hβ.2

end
end BoseEinstein

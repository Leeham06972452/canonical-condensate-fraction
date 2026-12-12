import BoseEinstein.WarmTransportHeldSiteUnaryEnvelope
import BoseEinstein.WarmTransportEndpointProfileBudgets

/-! Uniform clock and dilution scales for the ordered held unary comparison. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment MarkedSegment.WholePeriodBath OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal Topology

open private small_positive_rpow diluteThreshold_le_of_intervals diluteLossCoefficient_le_of_intervals
  bathLoss_le_of_time_le from BoseEinstein.OpenArmWholePeriodCanonicalHalfMassScales
open private confinement_loss_le_quarter ofReal_quarter ofReal_half from BoseEinstein.WholePeriodFreezeLossBudget
open private shifted_pair_factor_fraction_le from BoseEinstein.WarmTransportEndpointProfileBudgets

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2500000

/-- The measured home unary envelope and its incident-clearance cost on
all physical stitch records at the canonical whole-period clocks. -/
def WarmTransportHeldSiteEnvelopeBound (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
    (r u : ℝ) (cap visitors m : ℕ) (M ε : ℝ) : Prop :=
  (M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3)) ≤ ε ∧
    u ^ (1 / 16 : ℝ) ≤ r ∧
    ∀ (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm],
      s.armDuration.val = wholePeriodSegmentDuration T k / 2 → s.halfTime.val = (wholePeriodCanonicalHalfTime T).val →
      ∀ (fill : s.FreezeArm) (q : ℝ) (site : Fin 3 → Fin m) {sites : Set (Torus b.side)}, MeasurableSet sites →
      ∀ {l : ℕ} (mark : Fin (l + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
      (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen),
      let ρ := Measure.pi (fun _ : Fin (l + 1) ↦ (volume : Measure (Torus b.side)))
      let ν := s.warmTransportOrderedHeldMeasure t mark hRoot
      let w := s.warmTransportOrderedClosedRouteWeight t mark hRoot v r u (u ^ (1 / 16 : ℝ)) cap visitors fill q
      let μ := (deletionExteriorMeasure ν ρ w).restrict (s.warmTransportClosedRetainedHeldEvent t mark hRoot r sites)
      let labels := s.warmTransportOrderedHomeLabels t mark hRoot hFrozen (torusMeshCell b.side site)
      let norm := s.warmTransportOrderedNormalizedUnary t v r u (u ^ (1 / 16 : ℝ)) cap visitors fill mark hRoot hFrozen
      ∀ᵐ a ∂μ, ∀ i ∈ labels a, ∀ x, norm i (a, x) ≤ M / r ^ 3

/-- On the rounded width and clock bands, the envelope coefficient is
chosen before dilution and the incident clearance cost can be as small
as desired. The permitted cube uses the rounded terminal-width band. -/
theorem exists_warmTransportHeldSiteEnvelopeBound_of_intervals :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∃ M > 0,
      ∀ {ε rMin rMax βMin βMax : ℝ}, 0 < ε → 0 < rMin → rMin ≤ rMax → 0 < βMin → βMin ≤ βMax →
      ∀ (K countMax : ℕ), ∃ uMax > (0 : ℝ), ∃ LMin > (0 : ℝ),
        ∀ (b : Box) (T : Temperature) (v : Interaction) (k cap visitors : ℕ) (r u : ℝ),
          r ∈ Icc rMin rMax → T.val⁻¹ ∈ Icc βMin βMax → k ≤ K → cap ≤ countMax → visitors ≤ countMax →
          u ∈ Ioo 0 uMax → confinementRange v ≤ u ^ (4 / 5 : ℝ) → LMin ≤ b.side.val →
          (t₀ / (8 * Real.pi)) * r ^ 2 ≤ armDuration T.val⁻¹ k → armDuration T.val⁻¹ k ≤ 2 * t₀ * r ^ 2 →
          ∀ {m n : ℕ}, 0 < m → 0 < n → r = torusMeshWidth b.side m →
            (t₀ ^ 2 * r / 4) ^ 3 ≤ (torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ))) ^ 3 →
            WarmTransportHeldSiteEnvelopeBound b T k v r u cap visitors m M ε := by
  obtain ⟨c, Kq, hc, hKq, hQuality⟩ := exists_qualityLoss_deletionArmGood
  let spread := confinementTimeCap c Kq
  have hSpread : 0 < spread := confinementTimeCap_pos hc Kq
  let tMax := min (spread / 2) ((1 / 8 : ℝ) ^ 4)
  refine ⟨tMax, lt_min (half_pos hSpread) (by positivity), ?_⟩
  intro t₀ ht
  have htSpread : 2 * t₀ ≤ spread := by linarith only [(lt_min_iff.mp ht.2).1]
  have htTrim := (lt_min_iff.mp ht.2).2
  have ht₀ := ht.1
  have htOne : t₀ ≤ 1 := htTrim.le.trans (by norm_num)
  have hw₀ : 0 ≤ t₀ ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hw : t₀ ^ (1 / 4 : ℝ) < 1 / 2 := by
    have h := Real.rpow_lt_rpow ht.1.le htTrim (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    linarith only [h]
  let d := (t₀ ^ 2 / 4) ^ 3
  obtain ⟨M, hM, hEnvelope⟩ := exists_uniform_ae_warmTransportHeldSiteUnaryEnvelope
    (a := t₀ / (8 * Real.pi)) (b₀ := 2 * t₀) (η := 1 / 2) (d₀ := d)
    (by positivity) (by positivity) (by norm_num) (by dsimp [d]; positivity)
  refine ⟨M, hM, ?_⟩
  intro ε rMin rMax βMin βMax hε hrMin hrMax hβMin hβMax K countMax
  have hrMax₀ := hrMin.trans_le hrMax
  let timeMax := armDuration βMax K
  let CMax := (countMax : ℝ) * ((2 * halfPieces K : ℕ) : ℝ)
  let D := (timeMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
    (timeMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
    ((K : ℝ) * (((K : ℝ) + 1 / 2) * βMax + 1)) * (6 * (Real.sqrt (2 * Real.pi * (βMin / 2)))⁻¹) ^ 3 +
    (CMax * (timeMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3)
  let E := ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi) / (t₀ ^ 2 * rMin / 4) ^ 3
  let Q := (M / rMin ^ 3) * (((2 * countMax : ℕ) : ℝ) * (4 * Real.pi))
  let d₀ := diluteThreshold βMin (βMin / 2) rMax
  have hd₀ : 0 < d₀ := diluteThreshold_pos hβMin (by positivity) hrMax₀
  obtain ⟨d₁, hd₁, hSmall⟩ := small_positive_rpow (p := 1 / 4) (C := D) (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨d₂, hd₂, hBuffer⟩ := small_positive_rpow (p := 1 / 4) (C := 4) (ε := βMin / 2) (by norm_num) (by positivity)
  obtain ⟨d₃, hd₃, hRangeRoom⟩ := small_positive_rpow (p := 4 / 5) (C := 3) (ε := 2 * rMin) (by norm_num) (by positivity)
  obtain ⟨d₄, hd₄, hExclusion⟩ := small_positive_rpow (p := 3 / 16) (C := E) (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨d₅, hd₅, hClearRoom⟩ := small_positive_rpow (p := 1 / 16) (C := 1) (ε := rMin) (by norm_num) hrMin
  obtain ⟨d₆, hd₆, hCost⟩ := small_positive_rpow (p := 3 / 16) (C := Q) (ε := ε) (by norm_num) hε
  let uMax := min (1 / 4) (min d₀ (min d₁ (min d₂ (min d₃ (min d₄ (min d₅ d₆))))))
  have huMax : 0 < uMax := lt_min (by norm_num) (lt_min hd₀ (lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (lt_min hd₄ (lt_min hd₅ hd₆))))))
  refine ⟨uMax, huMax, 44 * rMax, by positivity, ?_⟩
  intro b T v k cap visitors r u hr hβ hk hCapMax hVisitorMax hu hRange hSide hTimeLow hTimeHigh m n hm hn hWidth hVol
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
  have hkP : halfPieces k ≤ halfPieces K := by unfold halfPieces; omega
  have hCMax : (visitors : ℝ) * ((2 * halfPieces k : ℕ) : ℝ) ≤ CMax := by
    have hVk : (visitors : ℝ) ≤ countMax := by exact_mod_cast hVisitorMax
    have hk' : ((2 * halfPieces k : ℕ) : ℝ) ≤ ((2 * halfPieces K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hkP
    exact mul_le_mul hVk hk' (by positivity) (by positivity)
  have hU : u < 1 / 4 ∧ u < d₀ ∧ u < d₁ ∧ u < d₂ ∧ u < d₃ ∧ u < d₄ ∧ u < d₅ ∧ u < d₆ := by
    simpa only [uMax, lt_min_iff] using hu.2
  obtain ⟨hu₁, hu₀, huD, huB, huR, huE, huS, huQ⟩ := hU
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
  have hClear := ((hClearRoom u ⟨hu.1,huS⟩).le.trans hr.1)
  rw [one_mul] at hClear
  have hPow : (u ^ (1 / 16 : ℝ)) ^ 3 = u ^ (3 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num
  let width := torusTerminalCubeWidth b.side m n (t₀ ^ (1 / 4 : ℝ))
  let δ := ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3) / width ^ 3
  have huPow : 0 ≤ u ^ (3 / 16 : ℝ) := Real.rpow_nonneg hu.1.le _
  have hδ : δ ≤ 1 / 2 := by
    have hWidthLo : (t₀ ^ 2 * rMin / 4) ^ 3 ≤ width ^ 3 := by
      refine (pow_le_pow_left₀ (by positivity : 0 ≤ t₀ ^ 2 * rMin / 4) ?_ 3).trans hVol
      gcongr
      exact hr.1
    have hCount : ((4 * visitors + cap : ℕ) : ℝ) ≤ ((5 * countMax : ℕ) : ℝ) := by
      have h : 4 * visitors + cap ≤ 5 * countMax := by omega
      exact_mod_cast h
    have hδE : δ ≤ E * u ^ (3 / 16 : ℝ) := by
      unfold δ E
      rw [hPow]
      have hRhs : ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi) / (t₀ ^ 2 * rMin / 4) ^ 3 * u ^ (3 / 16 : ℝ) =
          ((5 * countMax : ℕ) : ℝ) * (4 * Real.pi * u ^ (3 / 16 : ℝ)) / (t₀ ^ 2 * rMin / 4) ^ 3 := by ring
      rw [hRhs]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hCount (by positivity)) (by positivity) hWidthLo
    exact hδE.trans (hExclusion u ⟨hu.1,huE⟩).le
  refine ⟨?_, hClear, ?_⟩
  · have hCount : ((2 * cap : ℕ) : ℝ) ≤ ((2 * countMax : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hCapMax
    calc
      _ ≤ Q * u ^ (3 / 16 : ℝ) := by
        unfold Q
        rw [hPow]
        have hRhs : M / rMin ^ 3 * (↑(2 * countMax : ℕ) * (4 * Real.pi)) * u ^ (3 / 16 : ℝ) =
            M / rMin ^ 3 * (↑(2 * countMax : ℕ) * (4 * Real.pi * u ^ (3 / 16 : ℝ))) := by ring
        rw [hRhs]
        exact mul_le_mul (div_le_div_of_nonneg_left hM.le (by positivity)
          (pow_le_pow_left₀ hrMin.le hr.1 3)) (mul_le_mul_of_nonneg_right hCount (by positivity))
          (by positivity) (by positivity)
      _ ≤ _ := (hCost u ⟨hu.1,huQ⟩).le
  intro s t hExp hExt hArm hArmTime hHalf fill q site sites hSites l mark hRoot hFrozen
  have hNative : s.armDuration.val = time := by
    rw [hArmTime]
    change wholePeriodSegmentDuration T k / 2 = armDuration T.val⁻¹ k
    unfold wholePeriodSegmentDuration armDuration
    ring
  have hH : s.halfTime.val = β / 2 := hHalf
  have hSize : time ≤ b.side.val ^ 2 := by
    have hR : r ≤ b.side.val := by linarith only [hBox, hr₀]
    have hR₂ := pow_le_pow_left₀ hr₀.le hR 2
    have hWide : (2 * r) ^ 2 ≤ b.side.val ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hBox, hr₀]
    exact hTimeHigh.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr htOne) (sq_nonneg r), hR₂, hWide])
  have hVolume : d * r ^ 3 ≤ width ^ 3 := by
    simpa only [d, show (t₀ ^ 2 / 4) ^ 3 * r ^ 3 = (t₀ ^ 2 * r / 4) ^ 3 by ring] using hVol
  have hBudget : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 - (quality + s.openRootUnaryBathLoss u visitors) := by
    unfold OpenArmWholePeriodStitch.openRootUnaryBathLoss
    rw [hH]
    have h := shifted_pair_factor_fraction_le (show 0 ≤ (1 / 2 : ℝ) by norm_num) hLoss
    simpa only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using h
  apply hEnvelope b k s t v r u (u ^ (1 / 16 : ℝ)) cap visitors fill hm hn site hw₀ hw
    (Real.rpow_nonneg hu.1.le _) hClear hWidth (hNative.symm ▸ hTimeLow) (hNative.symm ▸ hTimeHigh)
    (hNative.symm ▸ hSize) hVolume hδ hBox hu.1 huOne (by linarith only [hH, hBuffer', hw₀, Real.rpow_nonneg hu.1.le (1 / 4 : ℝ)])
    (hNative.symm ▸ hCap) hFine (hNative.symm ▸ hScales.coarse_drift) (hNative.symm ▸ hScales.fine_drift)
    hRange (by linarith only [hRoom,hRange,hr₀]) (by linarith only [hRoom,hRange]) hGap quality ?_ hBudget
    q hSites mark hRoot hFrozen
  rw [hNative, hH, show 2 * (β / 2) = β by ring]
  exact hQuality hβ₀ hr₀ hu.1 hSpread (confinementRange_pos v).le hRange k le_rfl hTimeSpread hThreshold

end
end BoseEinstein

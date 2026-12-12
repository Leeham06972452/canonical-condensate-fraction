import BoseEinstein.WarmBoundedQuarterRelativeLongPinSpeed
import BoseEinstein.WarmBoundedQuarterBathScalePositiveClock
import BoseEinstein.WarmRoundedQuarterLongClock

/-! Choose the bounded replant scales before imposing physical retained inputs. -/
namespace BoseEinstein

open Filter MeasureTheory GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

noncomputable section

/-- The bounded relative held-root mean uses the same native geometry and
the same maximizing sector as the physical cap. -/
structure WarmRoundedBoundedRetainedData (W ζ gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (a : BoundedRepulsion) (T : Temperature) (K μ : ℝ) {n : ℕ} (S : Finset (Child n)) where
  coarseSize : ℕ
  coarseSize_pos : 0 < coarseSize
  fineSize_pos : 0 < n
  coarse : Finset (Child coarseSize)
  fiber : ℕ
  sites : coarse × Fin fiber ↪ Child n
  full_sites : Finset.univ.map sites = S
  home : ∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val
  width_lo : 4 * K ≤ torusMeshWidth full.side coarseSize
  width_hi : torusMeshWidth full.side coarseSize ≤ W * K
  fine_width : torusMeshWidth full.side n ≤ K
  growth : SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val)
    (torusMeshWidth full.side n) K 54 ζ
  previous : ℕ
  sector_le : previous + 1 ≤ full.particles
  active : let w := sparseProbeQuarterField full.side S gain
    staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ = staticFieldSectorRatio full (.bounded a) T w (-1) μ
      (previous + 1)
  wide : BoundedQuarterWideDensityCaps full a T S gain μ (6 * torusMeshWidth full.side coarseSize)
    (fun i : coarse ↦ torusMeshCenter full.side i.val) A
  lower : let b := full.withParticles (previous + 1)
    let w := sparseProbeQuarterField full.side S gain
    let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
    let H := torusMeshWidth full.side coarseSize
    let k := sparseWholePeriodArmIndex a.scatteringLength (scaledInverseTemperature 1 T) arm
    let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
    ENNReal.ofReal (δ * ((coarse.card : ℝ) * H ^ 3)) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b coarse origin k H (D * Real.sqrt t) clearance M i p.1 p.2.1).card ∂η

set_option maxHeartbeats 6400000 in
/-- Fix the probe gain and arm before the dilute and size limits. The
remaining measurements are the actual relative retained mean and wide cap. -/
theorem exists_warmRoundedBoundedLongSupply_of_retainedData_of_smallPeriod
    {W ζ δ A D clearance β₀ Mμ R₀ : ℝ} (hW : 0 < W) (hζ : ζ < 1)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance)
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hRA : R₀ ≤ A)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (M : ℕ) :
    ∃ gain arm quota u₀ : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧
      D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧ 0 < u₀ ∧
    ∀ (a : BoundedRepulsion) (T : Temperature), a.scatteringLength ≤ u₀ →
      a.range ≤ a.scatteringLength * R₀ → β₀ ≤ T.val⁻¹ →
      a.scatteringLength * scaledInverseTemperature 1 T ≤ arm / 2 →
    ∀ {κ : Type*} {box : Filter κ} (side : κ → SideLength), Tendsto (fun s ↦ (side s).val) box atTop →
    ∀ᶠ s in box, ∀ (full : Box), full.side = side s → ∀ {n : ℕ} (S : Finset (Child n)) {μ : ℝ}, μ ≤ Mμ →
      let K := (Real.sqrt a.scatteringLength)⁻¹
      Nonempty (WarmRoundedBoundedRetainedData W ζ gain arm δ A D clearance M full a T K μ S) →
      WarmRoundedQuarterLongSupply gain arm quota full (.bounded a) T μ S := by
  obtain ⟨Cself, Cbath, hCself, hCbath, K₁, hK₁, hPhysical⟩ :=
    exists_warmBoundedQuarterRelativeLongMean_of_pinSpeed (C := 54) (cβ := β₀ / 2)
      (by norm_num) hζ (half_pos hβ₀) hδ hA hMμ hR₀ hβ₀ hβ₀₁ M
  let sClear := min clearance (1 / 4)
  have hs : 0 < sClear := lt_min hClearance (by norm_num)
  obtain ⟨start, hStart, hStartβ, hBathScale⟩ := exists_warmBoundedQuarter_bathScale_of_periodLowerBound
    (J := 1) hCbath hδ hA (by norm_num) hβ₀ hs hs M hK₁
  obtain ⟨K₂, hK₂, hPhysical⟩ := hPhysical (half_pos hStart)
  obtain ⟨armBath, hArmBath, hBathScale⟩ := hBathScale hK₂
  let U : ℝ := 125 * (M : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let threshold := δ / (16 * (U + 1))
  have hThreshold : 0 < threshold := by dsimp only [threshold]; positivity
  let armSelf := (4 * Real.pi) * threshold / (Cself + 1)
  have hArmSelf : 0 < armSelf := by dsimp only [armSelf]; positivity
  let arm := min 2 (min ((4 * Real.pi) * armBath) (min armSelf (64 * Real.pi / (D ^ 2 + 1))))
  have ha : 0 < arm := by dsimp only [arm]; positivity
  have ha₂ : arm ≤ 2 := min_le_left _ _
  have haBath : arm ≤ (4 * Real.pi) * armBath := (min_le_right _ _).trans (min_le_left _ _)
  have haSelf : arm ≤ armSelf := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haR : D ^ 2 * arm ≤ 64 * Real.pi := by
    have h' := (min_le_right (2 : ℝ) _).trans ((min_le_right ((4 * Real.pi) * armBath) _).trans
      (min_le_right armSelf (64 * Real.pi / (D ^ 2 + 1))))
    have h := (le_div_iff₀ (show 0 < D ^ 2 + 1 by positivity)).mp h'
    nlinarith only [h, ha]
  let c₀ := arm / (8 * Real.pi * W ^ 2)
  let c₁ := arm / (64 * Real.pi)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨quota, ε₀, hQuota, hε₀, hPhysical⟩ := hPhysical hc₀ hc₁
  let gain := min ε₀ 1
  have hGain : 0 < gain := lt_min hε₀ zero_lt_one
  let clearanceScale := sClear / (R₀ + 1)
  have hClearanceScale : 0 < clearanceScale := by dsimp only [clearanceScale]; positivity
  obtain ⟨u₁, hu₁, hMic⟩ := exists_sparseProbeWarm_microscopicThreshold (W := W) hβ₀ one_pos ha hStart hClearanceScale
  let pinK := 2 / c₀
  have hPinK : 0 < pinK := by dsimp only [pinK]; positivity
  let u₀ := min u₁ (pinK⁻¹ ^ 2)
  have hu₀ : 0 < u₀ := lt_min hu₁ (by positivity)
  refine ⟨gain, arm, quota, u₀, hGain, min_le_right _ _, ha, ha₂, haR, hQuota, hu₀, ?_⟩
  intro a T haSmall hRange hβ hSmall κ box side hSide
  let u := a.scatteringLength
  let K := (Real.sqrt u)⁻¹
  let k := sparseWholePeriodArmIndex u (scaledInverseTemperature 1 T) arm
  let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
  let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
  have hu : 0 < u := a.scatteringLength_pos
  obtain ⟨huHalf, huS, huT, huβ, _, hKm⟩ := hMic hu (haSmall.trans (min_le_left _ _))
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos hu)
  have huK : u * K ^ 2 = 1 := by
    dsimp only [K]
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hSp : pinK ≤ K := by
    have hSqrt : Real.sqrt u ≤ pinK⁻¹ := by
      simpa only [Real.sqrt_sq (inv_nonneg.mpr hPinK.le)] using
        Real.sqrt_le_sqrt (haSmall.trans (min_le_right _ _))
    simpa only [inv_inv] using inv_anti₀ (Real.sqrt_pos_of_pos hu) hSqrt
  have hArm := sparseProbeWarm_nativeArm_bounds T hu ha hSmall
  have ht : 0 < t := (show 0 < arm / (8 * Real.pi * u) by positivity).trans_le hArm.1
  have hul : u * t ≤ arm / (4 * Real.pi) := by
    have h : u * t ≤ u * (arm / (4 * Real.pi * u)) := mul_le_mul_of_nonneg_left hArm.2 hu.le
    rwa [show u * (arm / (4 * Real.pi * u)) = arm / (4 * Real.pi) by field_simp] at h
  have hLocalSelf : Cself * u * t ≤ threshold := by
    have h := (le_div_iff₀ (show 0 < Cself + 1 by positivity)).mp haSelf
    have hBound : (4 * Real.pi) * (u * t) ≤ arm := by
      simpa only [mul_comm (u * t)] using (le_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hul
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.pi by positivity)
    calc
      (4 * Real.pi) * (Cself * u * t) ≤ ((4 * Real.pi) * (u * t)) * (Cself + 1) := by
        have := mul_le_mul_of_nonneg_left (show Cself ≤ Cself + 1 by linarith)
          (show 0 ≤ (4 * Real.pi) * (u * t) by positivity)
        nlinarith only [this]
      _ ≤ arm * (Cself + 1) := mul_le_mul_of_nonneg_right hBound (by positivity)
      _ ≤ _ := h
  have hWind : Tendsto (fun s ↦ ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail (side s).val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))) box (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ENNReal.Tendsto.const_mul
      ((tendsto_sparseWarmSelfWindingTail (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀))).comp hSide)
      (Or.inr (ENNReal.natCast_ne_top (count * (2 * halfPieces k) ^ 2)))
  obtain ⟨cutoff, hCutoff, hCutEq, hCutTime⟩ := exists_sparseProbeWarm_prefixTime T hβ hStart hStartβ huT
  have hBox := hSide.eventually_ge_atTop
    (max (6 * W * K + 1) (max (4 * K + 1) (max (Real.sqrt (2 * t)) (Real.sqrt (2 * β₀)))))
  filter_upwards [hBox, hWind.eventually_lt_const (ENNReal.ofReal_pos.mpr hThreshold)] with s hsSide hsWind
  intro full hSideEq n S μ hμ K' hData
  obtain ⟨data⟩ := hData
  let H := torusMeshWidth full.side data.coarseSize
  let w := sparseProbeQuarterField full.side S gain
  let j : Fin (full.particles + 1) := ⟨data.previous + 1, Nat.lt_succ_of_le data.sector_le⟩
  have hHlo : 4 * K ≤ H := data.width_lo
  have hHhi : H ≤ W * K := data.width_hi
  have hH : 1 ≤ H := by linarith only [hHlo, le_max_left 1 (64 * Real.pi * W / arm), hKm]
  have hSpeed : 64 * Real.pi * W / arm ≤ K := (le_max_right _ _).trans hKm
  obtain ⟨hLow, hHi, hUpper, hSpeedH, hReach⟩ := sparseProbeWarm_nativeArm_coarse_scales hu ha ha₂ hK hW huK
    hHlo hHhi hArm.1 hArm.2 hSpeed hD haR
  have hPin : (8 / Real.sqrt (2 * c₀)) * Real.sqrt (2 * t) ≤ t := by
    have hHpin : 8 ≤ c₀ * H := by
      have h := (div_le_iff₀ hc₀).mp (show 2 / c₀ ≤ K from hSp)
      have h' := mul_le_mul_of_nonneg_left hHlo hc₀.le
      nlinarith only [h, h']
    have hτpin : 64 ≤ c₀ * t := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hHpin 2
      have hLow' : c₀ * H ^ 2 ≤ t := hLow
      have h' := mul_le_mul_of_nonneg_left hLow' hc₀.le
      nlinarith only [h, h']
    apply (sq_le_sq₀ (by positivity) ht.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * t), div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * c₀), div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * c₀)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hτpin ht.le]
  have hsFull : max (6 * W * K + 1) (max (4 * K + 1) (max (Real.sqrt (2 * t)) (Real.sqrt (2 * β₀)))) ≤
      full.side.val := by simpa only [hSideEq] using hsSide
  have hSideH : 6 * H < full.side.val := by
    have h := (le_max_left (6 * W * K + 1) _).trans hsFull
    linarith only [h, hHhi]
  have hSideK : 4 * K < full.side.val := by
    have h := ((le_max_left (4 * K + 1) _).trans (le_max_right _ _)).trans hsFull
    linarith only [h]
  have hSquare {x : ℝ} (hx : 0 ≤ x) (h : Real.sqrt x ≤ full.side.val) : x ≤ full.side.val ^ 2 := by
    simpa only [Real.sq_sqrt hx] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hRoom : t + t ≤ full.side.val ^ 2 := by
    have h := hSquare (show 0 ≤ 2 * t by positivity)
      (((le_max_left (Real.sqrt (2 * t)) _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hsFull))
    linarith only [h]
  have hSideβ : 2 * β₀ ≤ full.side.val ^ 2 := hSquare (by positivity)
    (((le_max_right (Real.sqrt (2 * t)) _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hsFull))
  have hRangeS : a.range ≤ sClear := by
    have h := (le_div_iff₀ (by positivity : 0 < R₀ + 1)).mp huS
    linarith only [hRange, h, hu.le]
  have hStay : sClear + a.range ≤ 1 := by
    have h := min_le_right clearance (1 / 4 : ℝ)
    linarith only [hRangeS, h]
  have hGap : a.range + sClear + sClear ≤ 4 * clearance := by
    have h := min_le_left clearance (1 / 4 : ℝ)
    linarith only [hRangeS, h, hClearance]
  have hMesh : 8 * u ^ 2 ≤ T.val⁻¹ / 2 := by linarith only [huβ, hβ]
  have huβ' : u ^ 2 ≤ β₀ / 4 := by linarith only [huβ, hβ₀]
  have hBath : sparseProbeWarmBathCoefficient Cbath A H u t start sClear sClear data.coarse.card M K₁ K₂ ≤
      ENNReal.ofReal (δ / 8 * ((data.coarse.card : ℝ) * H ^ 3)) := by
    have hArm' : u * t ≤ armBath := hul.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
    simpa only [sparseProbeWarmBathCoefficient] using hBathScale data.coarse.card (show 0 ≤ H by linarith only [hH])
      (show 0 ≤ H by linarith only [hH]) (by rw [one_mul]) (mul_nonneg hu.le ht.le) hArm'
  have hSelf : ENNReal.ofReal (Cself * u * t) + ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail full.side.val (Real.sqrt (2 * t)) (8 / Real.sqrt (2 * c₀)) ≤
      ENNReal.ofReal (δ / (8 * (U + 1))) := by
    rw [hSideEq]
    refine (add_le_add (ENNReal.ofReal_le_ofReal hLocalSelf) hsWind.le).trans_eq ?_
    rw [← ENNReal.ofReal_add hThreshold.le hThreshold.le]
    congr 1
    dsimp only [threshold]
    field_simp
    norm_num
  have hGrowth : SparseTorusGrowth full.side
      (fun i : (Finset.univ.map data.sites) ↦ torusMeshCenter full.side i.val)
      (torusMeshWidth full.side n) K 54 ζ := by
    rw [data.full_sites]
    exact data.growth
  have hRangeA : a.range ≤ A * u :=
    hRange.trans ((mul_le_mul_of_nonneg_left hRA hu.le).trans_eq (mul_comm u A))
  have hLong := hPhysical full a T k data.coarseSize_pos data.fineSize_pos data.sector_le data.coarse data.sites
    hGain.le (min_le_left _ _) hμ data.fine_width hSideK hUpper hH hLow hHi hRoom
    hGrowth
    (by simpa only [data.full_sites] using data.active)
    (div_le_div_of_nonneg_right hβ (by norm_num)) hPin hβ hSideβ hu huHalf huβ' hMesh hSideH
    hRangeA hRange hs hs hStay hSpeedH hGap hReach
    cutoff hCutoff (hCutEq ▸ hStartβ) hCutTime (by simpa only [data.full_sites] using data.wide) data.home
    (by simpa only [data.full_sites] using data.lower) (by rwa [hCutEq]) hSelf
  refine ⟨j, data.active, ?_⟩
  change ENNReal.ofReal (quota * (S.card : ℝ) * (torusMeshWidth full.side n / 4) ^ 3) ≤
    (∫⁻ p, ((canonicalTerminalLongLabels (full.withParticles (data.previous + 1))
      (sparseProbeRegion full.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞)
      ∂canonicalStaticFieldTiltedLaw (full.withParticles (data.previous + 1)) (.bounded a) T w (-1))
  simpa only [data.full_sites] using hLong

/-- A fixed upper bound on the inverse temperature ensures the rounded
many-period arm fits at sufficiently small scattering length. -/
theorem exists_warmRoundedBoundedLongSupply_of_retainedData
    {W ζ δ A D clearance β₀ βHi Mμ R₀ : ℝ} (hW : 0 < W) (hζ : ζ < 1)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance)
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hRA : R₀ ≤ A)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (hβHi : 0 < βHi) (M : ℕ) :
    ∃ gain arm quota u₀ : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧
      D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧ 0 < u₀ ∧
    ∀ (a : BoundedRepulsion) (T : Temperature), a.scatteringLength ≤ u₀ →
      a.range ≤ a.scatteringLength * R₀ → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ βHi →
    ∀ {κ : Type*} {box : Filter κ} (side : κ → SideLength), Tendsto (fun s ↦ (side s).val) box atTop →
    ∀ᶠ s in box, ∀ (full : Box), full.side = side s → ∀ {n : ℕ} (S : Finset (Child n)) {μ : ℝ}, μ ≤ Mμ →
      let K := (Real.sqrt a.scatteringLength)⁻¹
      Nonempty (WarmRoundedBoundedRetainedData W ζ gain arm δ A D clearance M full a T K μ S) →
      WarmRoundedQuarterLongSupply gain arm quota full (.bounded a) T μ S := by
  obtain ⟨gain, arm, quota, u₀, hg, hg₁, ha, ha₂, hReach, hQuota, hu₀, hLong⟩ :=
    exists_warmRoundedBoundedLongSupply_of_retainedData_of_smallPeriod hW hζ hδ hA hD hClearance
      hMμ hR₀ hRA hβ₀ hβ₀₁ M
  let bound := arm / (8 * Real.pi * βHi)
  refine ⟨gain, arm, quota, min u₀ bound, hg, hg₁, ha, ha₂, hReach, hQuota,
    lt_min hu₀ (by dsimp only [bound]; positivity), ?_⟩
  intro a T haSmall hRange hβ hβ'
  refine hLong a T (haSmall.trans (min_le_left _ _)) hRange hβ ?_
  rw [sparseProbeWarm_scaledInverseTemperature_one]
  have h := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi * βHi)).mp
    (haSmall.trans (min_le_right _ _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ' (by positivity)) a.scatteringLength_pos.le).trans
    (by nlinarith only [h])

end
end BoseEinstein

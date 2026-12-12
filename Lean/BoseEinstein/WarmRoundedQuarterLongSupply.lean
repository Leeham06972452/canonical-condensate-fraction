import BoseEinstein.WarmRoundedQuarterLongClock

/-! Ordered native warm long quota from the physical coarse retained
population and its local density cap. -/

namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere
open scoped ENNReal Topology Classical

noncomputable section

/-- The native inputs to the warm hard-sphere replant are on the same
balanced witness and in the same maximizing sector. -/
structure WarmRoundedHardSphereRetainedData (W ζ gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (a : SideLength) (T : Temperature) (K μ : ℝ) {n : ℕ} (S : Finset (Child n)) where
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
  growth : SparseTorusGrowth full.side (fun i : S ↦ torusMeshCenter full.side i.val) (torusMeshWidth full.side n) K 54 ζ
  partition_pos : 0 < interactionPartitionFunction full (.hardSphere a) T
  previous : ℕ
  sector_le : previous + 1 ≤ full.particles
  active : let w := sparseProbeQuarterField full.side S gain
    staticFieldMaxSectorRatio full (.hardSphere a) T w (-1) μ = staticFieldSectorRatio full (.hardSphere a) T w (-1) μ (previous + 1)
  wide : SparseProbeQuarterWideDensityCaps full a T S gain μ (6 * torusMeshWidth full.side coarseSize)
    (fun i : coarse ↦ torusMeshCenter full.side i.val) A
  lower : let b := full.withParticles (previous + 1)
    let w := sparseProbeQuarterField full.side S gain
    let η := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
    let H := torusMeshWidth full.side coarseSize
    let k := sparseWholePeriodArmIndex a.val (scaledInverseTemperature 1 T) arm
    let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin full.side i.val
    ENNReal.ofReal (δ / 6 * (coarse.card : ℝ) * H ^ 3) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b coarse origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η

set_option maxHeartbeats 6500000 in
/-- Choose the coupling, window, arm fraction and output quota before the
native dilution and thermodynamic limits. The remaining data are the
physical coarse retained mean and wide density cap on a native witness. -/
theorem exists_warmRoundedHardSphereLongSupply_of_retainedData_of_smallPeriod
    {W ζ δ A D clearance β₀ Mμ : ℝ} (hW : 0 < W) (hζ : ζ < 1)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance) (hMμ : 0 ≤ Mμ)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (M : ℕ) :
    ∃ gain arm quota u₀ : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧
    0 < quota ∧ 0 < u₀ ∧
    ∀ (a : SideLength) (T : Temperature), a.val ≤ u₀ → β₀ ≤ T.val⁻¹ →
      a.val * scaledInverseTemperature 1 T ≤ arm / 2 →
    ∀ {κ : Type*} {box : Filter κ} (side : κ → SideLength), Tendsto (fun s ↦ (side s).val) box atTop →
    ∀ᶠ s in box, ∀ (full : Box), full.side = side s → ∀ {n : ℕ} (S : Finset (Child n)) {μ : ℝ}, μ ≤ Mμ →
      let K := (Real.sqrt a.val)⁻¹
      Nonempty (WarmRoundedHardSphereRetainedData W ζ gain arm δ A D clearance M full a T K μ S) →
        WarmRoundedQuarterLongSupply gain arm quota full (.hardSphere a) T μ S := by
  obtain ⟨B, J, C, hB, hJ, hC, K₁, hK₁, hGain⟩ :=
    exists_sparseProbeWarmHardSphere_activeRelativeDensity (A₀ := 54) (by norm_num) hζ (half_pos hβ₀) hMμ
      (show (0 : ℝ) ≤ 1 by norm_num) hβ₀ hβ₀₁ hδ
  let sClear := min clearance (1 / 4)
  have hS : 0 < sClear := lt_min hClearance (by norm_num)
  obtain ⟨t, ht, htβ, hBathScale⟩ := exists_sparseProbeWarm_contactScale hC hδ hA hS hS hβ₀ M hK₁
  obtain ⟨K₂, hK₂, hGain⟩ := hGain (half_pos ht)
  obtain ⟨armBath, hArmBath, hBathSmall⟩ := hBathScale hK₂
  obtain ⟨ε₀, armDry, hε₀, hArmDry, hDry⟩ := exists_sparseProbeWarm_dryScale hB hJ
  let gain := min ε₀ 1
  let arm := min 2 (min ((4 * Real.pi) * armBath) (min ((4 * Real.pi) * armDry) (64 * Real.pi / (D ^ 2 + 1))))
  have hg : 0 < gain := lt_min hε₀ zero_lt_one
  have ha : 0 < arm := by dsimp only [arm]; positivity
  have ha₂ : arm ≤ 2 := min_le_left _ _
  have haBath : arm ≤ (4 * Real.pi) * armBath := (min_le_right _ _).trans (min_le_left _ _)
  have haDry : arm ≤ (4 * Real.pi) * armDry := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haR : D ^ 2 * arm ≤ 64 * Real.pi := by
    have haR' := (min_le_right (2 : ℝ) _).trans ((min_le_right ((4 * Real.pi) * armBath) _).trans
      (min_le_right ((4 * Real.pi) * armDry) (64 * Real.pi / (D ^ 2 + 1))))
    have h := (le_div_iff₀ (show 0 < D ^ 2 + 1 by positivity)).mp haR'
    nlinarith only [h, ha]
  let c₀ := arm / (8 * Real.pi * W ^ 2)
  let c₁ := arm / (64 * Real.pi)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨quota, hQuota, hGain⟩ := hGain hc₀ hc₁
  obtain ⟨u₀, hu₀, hMic⟩ := exists_sparseProbeWarm_microscopicThreshold (W := W) hβ₀ one_pos ha ht hS
  refine ⟨gain, arm, quota, u₀, hg, min_le_right _ _, ha, ha₂, haR, hQuota, hu₀, ?_⟩
  intro a T haSmall hβ hSmall κ box side hSide
  let u := a.val
  let K := (Real.sqrt u)⁻¹
  let k := sparseWholePeriodArmIndex u (scaledInverseTemperature 1 T) arm
  let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
  let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
  have hu : 0 < u := a.property
  obtain ⟨hu₁, huS, huT, huβ, _, hKm⟩ := hMic hu haSmall
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos hu)
  have huK : u * K ^ 2 = 1 := by
    dsimp only [K]
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hArm := sparseProbeWarm_nativeArm_bounds T hu ha hSmall
  have hl : 0 < l := (show 0 < arm / (8 * Real.pi * u) by positivity).trans_le hArm.1
  have hul : u * l ≤ arm / (4 * Real.pi) := by
    have h := mul_le_mul_of_nonneg_left hArm.2 hu.le
    rwa [show u * (arm / (4 * Real.pi * u)) = arm / (4 * Real.pi) by field_simp] at h
  obtain ⟨cutoff, hCutoff, hCutEq, hCutTime⟩ := exists_sparseProbeWarm_prefixTime T hβ ht htβ huT
  have hBox := hSide.eventually_ge_atTop
    (max 1 (max (6 * W * K + 1) (max (4 * K + 1) (max (Real.sqrt (2 * l)) (Real.sqrt (2 * β₀))))))
  have hWind := eventually_sparseProbeWarm_winding_le side hSide hc₀ hl (by norm_num : (0 : ℝ) < 1 / 8)
    (count * (2 * halfPieces k) ^ 2)
  filter_upwards [hBox, hWind] with x hx hWind
  intro full hSideEq n S μ hμ K' hData
  obtain ⟨data⟩ := hData
  let H := torusMeshWidth full.side data.coarseSize
  let w := sparseProbeQuarterField full.side S gain
  let j : Fin (full.particles + 1) := ⟨data.previous + 1, Nat.lt_succ_of_le data.sector_le⟩
  have hHlo : 4 * K ≤ H := data.width_lo
  have hHhi : H ≤ W * K := data.width_hi
  have hH : 1 ≤ H := by linarith only [hHlo, le_max_left 1 (64 * Real.pi * W / arm), hKm]
  have hSpeed : 64 * Real.pi * W / arm ≤ K := (le_max_right _ _).trans hKm
  obtain ⟨hLow, hHi, hUpper, hPin, hR⟩ := sparseProbeWarm_nativeArm_coarse_scales hu ha ha₂ hK hW huK
    hHlo hHhi hArm.1 hArm.2 hSpeed hD haR
  have hL : (side x).val ≤ full.side.val := by rw [hSideEq]
  simp only [max_le_iff] at hx
  have hSide₁ : 4 * K < full.side.val := by
    linarith only [hx.2.2.1.trans hL]
  have hSide₂ : 6 * H < full.side.val := by
    linarith only [hx.2.1.trans hL, hHhi]
  have hRoom : l + l ≤ full.side.val ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) full.side.property.le).mpr (hx.2.2.2.1.trans hL)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * l)] at h
    linarith only [h]
  have hSideβ : 2 * β₀ ≤ full.side.val ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) full.side.property.le).mpr (hx.2.2.2.2.trans hL)
    rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * β₀)] at h
  have hGap : a.val + sClear + sClear ≤ 4 * clearance := by
    have hs := min_le_left clearance (1 / 4 : ℝ)
    linarith only [huS, hs, hClearance]
  have hStay : sClear + a.val ≤ 1 := by
    have hs := min_le_right clearance (1 / 4 : ℝ)
    linarith only [huS, hs]
  have hMesh : 8 * u ^ 2 ≤ T.val⁻¹ / 2 := by linarith only [huβ, hβ]
  have huβ' : u ^ 2 ≤ β₀ / 4 := by linarith only [huβ, hβ₀]
  have hulBath : u * l ≤ armBath := hul.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  have hulDry : u * l ≤ armDry := hul.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  have hE := hBathSmall data.coarse.card (show 0 ≤ H by linarith only [hH]) (mul_nonneg hu.le hl.le) hulBath
  have hErr := hWind (show 0 ≤ H by linarith only [hH]) hLow
  rw [← hSideEq] at hErr
  have hDry' := hDry (min_le_left ε₀ 1) hulDry hErr
  have hGrowth : SparseTorusGrowth full.side
      (fun i : (Finset.univ.map data.sites) ↦ torusMeshCenter full.side i.val) (torusMeshWidth full.side n) K 54 ζ :=
    data.full_sites.symm ▸ data.growth
  have hLong := hGain full a T k data.coarseSize_pos data.fineSize_pos data.sector_le data.coarse data.sites
    hg.le hμ hA hβ hSideβ data.partition_pos hu hu₁ huβ' hMesh hH hSide₂ (by rw [mul_one])
    hS hS hStay hGap hR data.fine_width hSide₁ (by linarith only [hβ])
    hGrowth hUpper hLow hHi hRoom hPin
    (by simpa only [data.full_sites] using data.active)
    M cutoff hCutoff (by rwa [hCutEq]) hCutTime (by simpa only [data.full_sites] using data.wide) data.home
    (by simpa only [data.full_sites] using data.lower) (by rwa [hCutEq]) hDry'
  have hLong' : quota * volume.real (sparseProbeRegion full.side S (1 / 4)) ≤
      ∫ p, ((canonicalTerminalLongLabels (full.withParticles j) (sparseProbeRegion full.side S (1 / 4)) (halfPieces k) p).card : ℝ)
        ∂canonicalStaticFieldTiltedLaw (full.withParticles j) (.hardSphere a) T w (-1) := by
    simpa only [data.full_sites] using hLong
  have hZj := wholePeriod_partition_pos_withParticles_le full (.hardSphere a) T data.partition_pos data.sector_le
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S gain
  have hwAbs (x : Torus full.side) : |w x| ≤ gain / (torusMeshWidth full.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hg.le x)).trans_le
      (sparseProbeQuarterField_le full.side S hg.le x)
  let _ := isProbabilityMeasure_canonicalLoopMeasure (full.withParticles j) (.hardSphere a) T hZj
  let law := canonicalStaticFieldTiltedLaw (full.withParticles j) (.hardSphere a) T w (-1)
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation (full.withParticles j) T hw)
    (abs_canonicalStaticFieldOccupation_le (full.withParticles j) T hwAbs) _
  exact ⟨j, data.active, sparseProbeWarm_lintegral_halfOpenLong_ge_of_realMean
    (full.withParticles j) data.fineSize_pos S (halfPieces k) law quota hLong'⟩

/-- A fixed upper bound on the inverse temperature ensures the rounded
many-period arm fits at sufficiently small scattering length. -/
theorem exists_warmRoundedHardSphereLongSupply_of_retainedData
    {W ζ δ A D clearance β₀ βHi Mμ : ℝ} (hW : 0 < W) (hζ : ζ < 1)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance) (hMμ : 0 ≤ Mμ)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) (hβHi : 0 < βHi) (M : ℕ) :
    ∃ gain arm quota u₀ : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧
    0 < quota ∧ 0 < u₀ ∧
    ∀ (a : SideLength) (T : Temperature), a.val ≤ u₀ → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ βHi →
    ∀ {κ : Type*} {box : Filter κ} (side : κ → SideLength), Tendsto (fun s ↦ (side s).val) box atTop →
    ∀ᶠ s in box, ∀ (full : Box), full.side = side s → ∀ {n : ℕ} (S : Finset (Child n)) {μ : ℝ}, μ ≤ Mμ →
      let K := (Real.sqrt a.val)⁻¹
      Nonempty (WarmRoundedHardSphereRetainedData W ζ gain arm δ A D clearance M full a T K μ S) →
        WarmRoundedQuarterLongSupply gain arm quota full (.hardSphere a) T μ S := by
  obtain ⟨gain, arm, quota, u₀, hg, hg₁, ha, ha₂, hReach, hQuota, hu₀, hLong⟩ :=
    exists_warmRoundedHardSphereLongSupply_of_retainedData_of_smallPeriod hW hζ hδ hA hD hClearance hMμ
      hβ₀ hβ₀₁ M
  let bound := arm / (8 * Real.pi * βHi)
  refine ⟨gain, arm, quota, min u₀ bound, hg, hg₁, ha, ha₂, hReach, hQuota,
    lt_min hu₀ (by dsimp only [bound]; positivity), ?_⟩
  intro a T haSmall hβ hβ'
  refine hLong a T (haSmall.trans (min_le_left _ _)) hβ ?_
  rw [sparseProbeWarm_scaledInverseTemperature_one]
  have h := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi * βHi)).mp
    (haSmall.trans (min_le_right _ _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ' (by positivity)) a.property.le).trans
    (by nlinarith only [h])

end
end BoseEinstein

import BoseEinstein.SparseProbeBoundedColdQuarterFiniteDensity
import BoseEinstein.SparseProbeBoundedColdQuarterNativeContactClock
import BoseEinstein.ColdQuarterOrderedFineCounts
import BoseEinstein.ColdBoundedQuarterSelectedWideCaps
import BoseEinstein.WarmSelectedQuarterFineCounts

/-! The bounded cold subperiod replant on the original rounded witness. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

noncomputable section

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original active coarse filling suffices for bounded quarter
density in the positive healing-clock cold subperiod regime. -/
theorem exists_ordered_boundedColdQuarterActiveDensity_uniform_of_originalFilling
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ δ coarseMultiplier period : ℝ} (hζ : ζ < 1) (hδ : 0 < δ)
    (hMultiplier : 4 ≤ coarseMultiplier) (hPeriod₀ : 0 < period)
    (hPeriod : ∀ᶠ i in atTop,
      period ≤ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
        (densityDilationTemperature (hρ i) (T i)).val⁻¹) :
    ∃ εMax density : ℝ, 0 < εMax ∧ εMax ≤ 1 ∧ 0 < density ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    (EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling coarseMultiplier (coarseMultiplier * (base : ℝ)) ε (2 * δ) 0) coarseMultiplier →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (fun b v τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b v τ S ε μ density) coarseMultiplier) := by
  let W := coarseMultiplier * (base : ℝ)
  let v := Interaction.bounded a
  let R₀ := a.range / v.scatteringLength
  let Mμ : ℝ := 108 / rescaledKineticCoefficient
  have hW : 4 ≤ W := by
    have hB : (1 : ℝ) ≤ (base : ℝ) := by exact_mod_cast hBase
    exact hMultiplier.trans (le_mul_of_one_le_right (by linarith only [hMultiplier]) hB)
  have hR₀ : 0 ≤ R₀ := div_nonneg a.range_pos.le v.scatteringLength_pos.le
  have hMμ : 0 ≤ Mμ := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  obtain ⟨A, hA, hWide⟩ := exists_eventually_coldBoundedQuarterSelectedWideCaps a ρ T hρ hρ₀ hCold
    hBase hζ.le hMultiplier
  obtain ⟨r₀, hr₀, clearance, hClearance, hFine⟩ := exists_eventually_coldQuarterActiveFineCounts
    v ρ T hρ hρ₀ hCold hBase (coarseMultiplier := coarseMultiplier) hζ.le hδ
  obtain ⟨fraction, duration, ε₀, density, hFraction, hFraction₁, hFracPeriod, hd, hε₀, hDensity, hGain⟩ :=
    exists_sparseProbeBoundedColdQuarterActiveDensity_of_physicalFilling (C := 54) (by norm_num)
      hζ hW hA hMμ hR₀ hδ hr₀ hClearance (fractionCap := period / 4) (by positivity)
  let εMax := min ε₀ 1
  refine ⟨εMax, density, lt_min hε₀ zero_lt_one, min_le_right _ _, hDensity, ?_⟩
  intro ε hε hεMax hFill
  have hε₁ : ε ≤ 1 := hεMax.trans (min_le_right _ _)
  have hFine' := hFine ⟨hε.le, hε₁⟩
  have hPer : ∀ᶠ i in atTop, 4 * fraction ≤ (v.densityDilation (hρ i)).scatteringLength *
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ := hPeriod.mono fun i hi ↦ by linarith only [hFracPeriod, hi]
  let rangeBound := min clearance (1 / 2)
  have hClock' := eventually_sparseProbeBoundedColdQuarter_nativeContactClock a ρ T hρ (hρ₀.mono_right nhdsWithin_le_nhds)
    (arm := fraction) (duration := duration) (reach := 1) (chart := W) (rStay := 1 - rangeBound)
    hFraction le_rfl hd zero_lt_one (by linarith only [hW]) (by have : 0 < rangeBound := lt_min hClearance (by norm_num); linarith) hPer
  have hK := tendsto_densityDilationHealingLength v ρ hρ (hρ₀.mono_right nhdsWithin_le_nhds)
  unfold EventuallyColdRoundedWitnesses at hFill hFine' ⊢
  filter_upwards [hFill, hFine', hWide] with nominal hnFill hnFine hnWide
  filter_upwards [hnFill, hnFine, hnWide, hClock', hPer, hK.eventually_ge_atTop 1,
    hK.eventually_ge_atTop ((base : ℝ) * nominal)] with i hiFill hiFine hiWide hiClock hiPer hiK hiNominal
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (6 * W * densityDilationHealingLength v (hρ i))
  filter_upwards [hiFill, hiFine, hiWide, hSide] with box hbFill hbFine hbWide hbSide
  intro b v' τ K μ mesh m r n N V hV hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i)) (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  let u := v'.scatteringLength
  let H := torusMeshWidth b.side n
  let S := subperiodWitnessSites V hValid
  let t := fraction * K ^ 2
  have hv' : v' = .bounded a' := rfl
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hm := mesh.siteCount_pos hBase
  have hn : 0 < n := pow_pos hBase _
  have hHeq : H = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hSelectedLo : coarseMultiplier * K ≤ H := hHeq ▸ mesh.coarseSide_mem.1
  have hLo : 4 * K ≤ H := (mul_le_mul_of_nonneg_right hMultiplier (zero_le_one.trans hiK)).trans hSelectedLo
  have hHi : H ≤ W * K := by
    rw [hHeq]
    exact mesh.coarseSide_mem.2.le.trans_eq (by dsimp only [W]; ring)
  have hRK : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiNominal
  obtain ⟨hu, hu₁, huDuration, hDuration, huMesh, huArm, hOneH, hSpeed, _, _, _, hRange, hRangeSmall⟩ := hiClock
  have hUpperSpeed : 3 * H ≤ t := by
    change 3 * (W * (1 * K)) ≤ t at hSpeed
    linarith only [hHi, hSpeed]
  have hLargeT : 1 ≤ t := by
    change 1 ≤ W * (1 * K) at hOneH
    change 3 * (W * (1 * K)) ≤ t at hSpeed
    linarith only [hOneH, hSpeed]
  have hBigSide : 6 * H < b.side.val := by
    change 6 * W * K < b.side.val at hbSide
    nlinarith only [hHi, hbSide]
  have huK : u * K ^ 2 = 1 := by
    change u * (Real.sqrt u)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hut : u * t = fraction := by
    change u * (fraction * K ^ 2) = _
    rw [mul_left_comm, huK, mul_one]
  have hμ : 0 ≤ μ := mul_nonneg hMμ hu.le
  have hμt : μ * t ≤ Mμ := by
    change Mμ * u * t ≤ Mμ
    rw [mul_assoc, hut]
    exact mul_le_of_le_one_right hMμ hFraction₁
  have hPeriod' : 4 * t ≤ τ.val⁻¹ := by
    apply (mul_le_mul_iff_right₀ hu).mp
    calc
      u * (4 * t) = 4 * (u * t) := by ring
      _ ≤ u * τ.val⁻¹ := hut ▸ hiPer
  have hRange' : a'.range ≤ u * R₀ := by rw [hRange, mul_comm]
  have hRangeSmall' : a'.range ≤ rangeBound := by
    change 1 - rangeBound + a'.range ≤ 1 at hRangeSmall
    linarith only [hRangeSmall]
  obtain ⟨coarse, hCoarse, fiber, sites, hSites, hHome, hSep, hCaps⟩ := hbWide mesh V hV hValid
  let _ : Nonempty coarse := ⟨⟨hCoarse.choose, hCoarse.choose_spec⟩⟩
  let w := sparseProbeQuarterField b.side S ε
  let ratio (j : Fin (b.particles + 1)) := staticFieldSectorRatio b v' τ w (-1) μ j
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  have hActive : staticFieldMaxSectorRatio b v' τ w (-1) μ = ratio j :=
    le_antisymm (Finset.sup'_le _ _ hj) (staticFieldSectorRatio_le_max b v' τ w (-1) μ j)
  have hFill' := hbFill mesh V hV hValid coarse sites hCoarse hLo hSelectedLo hHi hSites hHome hSep j hActive
  let law := canonicalStaticFieldTiltedLaw (b.withParticles j) v' τ w (-1)
  have hFillMass : δ * ((coarse.card : ℝ) * H ^ 3) ≤
      ∫ p, canonicalTerminalCount (b.withParticles j) (exchangeCoarseMeshRegion b.side coarse) (fun _ ↦ univ) p ∂law := by
    convert hFill' using 1
    ring
  have hPositive : 0 < ∫ p, canonicalTerminalCount (b.withParticles j) (exchangeCoarseMeshRegion b.side coarse)
      (fun _ ↦ univ) p ∂law :=
    (mul_pos hδ (mul_pos (Nat.cast_pos.mpr hCoarse.card_pos) (pow_pos (by linarith only [hLo, hiK]) 3))).trans_le hFillMass
  have hj₀ : 0 < j.val := sparseProbeWarm_positiveSector_of_positive_count b j _ law hPositive
  let previous := j.val - 1
  have hPrev : previous + 1 = j.val := Nat.sub_add_cancel hj₀
  have hPrevLe : previous + 1 ≤ b.particles := hPrev.symm ▸ Nat.le_of_lt_succ j.isLt
  have hJ : (⟨previous + 1, Nat.lt_succ_of_le hPrevLe⟩ : Fin (b.particles + 1)) = j := Fin.ext hPrev
  have hFine'' := hbFine mesh V hV hValid coarse sites hCoarse hLo hHi hSites hHome hSep j hj₀ hActive
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthSites : SparseTorusGrowth b.side (fun i : (Finset.univ.map sites) ↦ torusMeshCenter b.side i.val) r K 54 ζ := by
    rw [hSites]
    exact hGrowth
  have hCapSites : BoundedQuarterWideDensityCaps b a' τ (Finset.univ.map sites) ε μ (6 * H)
      (fun i : coarse ↦ torusMeshCenter b.side i.val) A := by
    rw [hSites]
    exact hCaps hε.le hε₁
  have hResult := hGain b a' τ hm hn hPrevLe coarse sites hε.le (hεMax.trans (min_le_left _ _)) hμ hiK hu hu₁ huDuration hRange'
    (hRangeSmall'.trans (min_le_left _ _)) (hRangeSmall'.trans (min_le_right _ _))
    hLargeT hDuration huMesh huArm hμt hPeriod' hLo hHi hUpperSpeed hBigSide hRK hHome hSep hGrowthSites hCapSites
  rw [hSites, hJ, ← hv'] at hResult
  exact hResult hActive hFine'' hFillMass

/-- Fix any permitted positive gain in the bounded cold subperiod result. -/
theorem exists_ordered_boundedColdQuarterActiveDensity_of_originalFilling
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ δ coarseMultiplier period : ℝ} (hζ : ζ < 1) (hδ : 0 < δ)
    (hMultiplier : 4 ≤ coarseMultiplier) (hPeriod₀ : 0 < period)
    (hPeriod : ∀ᶠ i in atTop,
      period ≤ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
        (densityDilationTemperature (hρ i) (T i)).val⁻¹) :
    ∃ ε density : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < density ∧
    (EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling coarseMultiplier (coarseMultiplier * (base : ℝ)) ε (2 * δ) 0) coarseMultiplier →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (fun b v τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b v τ S ε μ density) coarseMultiplier) := by
  obtain ⟨ε, density, hε, hε₁, hDensity, h⟩ := exists_ordered_boundedColdQuarterActiveDensity_uniform_of_originalFilling
    a ρ T hρ hρ₀ hCold hBase hζ hδ hMultiplier hPeriod₀ hPeriod
  exact ⟨ε, density, hε, hε₁, hDensity, h hε le_rfl⟩

end
end BoseEinstein

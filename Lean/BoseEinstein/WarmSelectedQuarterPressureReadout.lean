import BoseEinstein.WarmSelectedRoundedWitness
import BoseEinstein.WarmQuarterPhysicalPressureAndTail

/-! Retained supply, thermal bath contacts, and pressure on the selected witnesses. -/
namespace BoseEinstein

open Classical Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private warmQuarter_scaledInverseTemperature_densityDilation from BoseEinstein.WarmQuarterPoissonNormalization

noncomputable section

/-- A uniform linear dilute bound on the weighted physical thermal bath
loss supplies every prescribed fixed-cutoff contact tolerance. -/
theorem eventually_warmSelectedQuarterWeightedBathBudget_of_linear
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (base : ℕ) (ζ gain : ℝ) (P : ℕ)
    {C tolerance : ℝ} (hTolerance : 0 < tolerance)
    (hLinear : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (fun b w τ _ μ _ S ↦
      WarmRoundedQuarterWeightedBathBudget gain (C * w.scatteringLength) P b w τ μ S)) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (fun b w τ _ μ _ S ↦
      WarmRoundedQuarterWeightedBathBudget gain tolerance P b w τ μ S) := by
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hSmall : ∀ᶠ i in atTop, C * u i ≤ tolerance := by
    have h := hu.const_mul C
    rw [mul_zero] at h
    exact (h.eventually_lt_const hTolerance).mono fun _ hi ↦ hi.le
  unfold EventuallyWarmRoundedWitnesses at hLinear ⊢
  filter_upwards [hLinear] with nominal hn
  filter_upwards [hn, hSmall] with i hi hiSmall
  filter_upwards [hi] with box hb
  intro b w τ K μ mesh m r n L V hV hValid
  let S := subperiodWitnessSites V hValid
  let frac := ((S.card : ℝ) * (r / 4) ^ 3 / b.volume)
  have hfrac : 0 ≤ frac := by
    have hr : 0 ≤ r := div_nonneg b.side.property.le (Nat.cast_nonneg _)
    dsimp only [frac]
    positivity [b.volume_pos]
  intro j hj k hk hFit
  have h := hb mesh V hV hValid j hj k hk hFit
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hiSmall hfrac))

set_option maxHeartbeats 3000000 in
/-- On every native balanced warm witness, one positive long quota and a
uniform weighted thermal bath-contact estimate imply the ordered negative
pressure. The finite thermal cutoff, tighter fugacity tolerance, and all
fixed-cycle self-contact costs are supplied by the original physical limits. -/
theorem eventually_warmSelectedQuarterNegativePressure_of_retainedAndThermalBath
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain arm quota : ℝ}
    (hGain : 0 < gain) (hArm : 0 < arm) (hQuota : 0 < quota)
    (hRetained : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S))
    (hBath : ∀ (P : ℕ) (tolerance : ℝ), 0 < tolerance →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ WarmRoundedQuarterWeightedBathBudget gain tolerance P b w τ μ S)) :
    EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S) := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  let c := 108 / rescaledKineticCoefficient
  let β (i : ℕ) := scaledInverseTemperature 1 (τ i)
  let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  obtain ⟨hNative, hβOriginal⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hβ : Tendsto β atTop (𝓝 βlim) := hβOriginal.congr
    fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have huβ : Tendsto (fun i ↦ u i * β i) atTop (𝓝 0) := by
    simpa only [Pi.mul_apply, zero_mul] using hu.mul hβ
  have hClock := tendsto_sparseWholePeriodArmClock_cutoff_atTop hArm
    (Eventually.of_forall fun i ↦ mul_pos (w i).scatteringLength_pos (scaledInverseTemperature_pos one_pos (τ i))) huβ
  obtain ⟨P, hP, d, hd, hdMax, hThermal⟩ :=
    exists_eventually_warmQuarterThermalCutoffAndNormalization v ρ T hρ hρ₀ (gain := gain)
      hθ hθ₁ hWarm (half_pos hQuota)
  let δ := min d (1 / 8 : ℝ)
  have hδ : 0 < δ := lt_min hd (by norm_num)
  have hδ₁ : δ ≤ 1 / 8 := min_le_right _ _
  have hδd : δ ≤ d := min_le_left _ _
  have hNorm := eventually_warmQuarterPoissonNormalization v ρ T hρ hρ₀ (gain := gain) hθ hθ₁ hWarm P hδ
  have hBath' := hBath P (δ / 4) (by positivity)
  have hFugacity : ∀ᶠ i in atTop, (c * u i) * ((P : ℝ) * (τ i).val⁻¹) ≤ 1 / 5 := by
    have h : Tendsto (fun i ↦ (c * u i) * ((P : ℝ) * (τ i).val⁻¹)) atTop (𝓝 0) := by
      simpa only [Pi.mul_apply, mul_zero, zero_mul] using (hu.const_mul c).mul (hNative.const_mul (P : ℝ))
    exact (h.eventually_lt_const (by norm_num)).mono fun _ hh ↦ hh.le
  have hSupport := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  let F := volumeThenDilute (atTop : Filter ℕ) ρ
  let B (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  have hFst : Tendsto (Prod.fst : ℕ × Box → ℕ) F atTop := tendsto_volumeThenDilute_fst atTop ρ
  have hRange : Tendsto (fun i ↦ confinementRange (w i)) atTop (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (4 / 5 : ℝ) (Or.inr (by norm_num))).tendsto.comp hu
    rw [Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)] at hPow
    exact squeeze_zero' (Eventually.of_forall fun i ↦ (confinementRange_pos (w i)).le)
      (eventually_confinementRange_densityDilation_le v ρ hρ hρ₀) hPow
  have hHeat : Tendsto (fun p ↦ (B p).side.val ^ 2 * (τ p.1).val) F atTop := by
    apply tendsto_atTop.mpr
    intro M
    apply (eventually_volumeThenDilute ρ).mpr
    refine Eventually.of_forall fun i ↦ tendsto_atTop.mp ?_ M
    exact (((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i)))).atTop_mul_const (τ i).property)
  have hSelf (n : ℕ) := eventually_warmQuarterThermalSelfContact_le B (w ∘ Prod.fst) (τ ∘ Prod.fst)
    (fun _ ↦ 1) (fun _ ↦ one_pos) hβlim (hβ.comp hFst)
    (by simpa only [densityLength, Real.one_rpow, div_one, Function.comp_def] using hRange.comp hFst)
    hHeat n (half_pos hδ)
  have hSelfAll := (eventually_volumeThenDilute ρ).mp
    ((eventually_all_finset (I := Finset.range P)).mpr fun n _ ↦ hSelf n)
  unfold EventuallyWarmRoundedWitnesses at hRetained hBath' ⊢
  filter_upwards [hThermal, hNorm, hRetained, hBath', eventually_ge_atTop (1 : ℝ)]
    with nominal hnReturn hnNorm hnRetained hnBath hNominal
  filter_upwards [hnReturn, hnNorm, hnRetained, hnBath, hSelfAll, hSupport, hFugacity, tendsto_atTop.mp hClock P]
    with i hiReturn hiNorm hiRetained hiBath hiSelf hiSupport hiFugacity hiClock
  filter_upwards [hiReturn, hiNorm, hiRetained, hiBath, hiSelf, hiSupport]
    with box hbReturn hbNorm hbRetained hbBath hbSelf hbSupport
  intro b v' T' K mesh m r n L V hV hValid
  let μ := c * v'.scatteringLength
  let S := subperiodWitnessSites V hValid
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let s := gain / r ^ 2
  let Q := halfPieces (sparseWholePeriodArmIndex v'.scatteringLength (scaledInverseTemperature 1 T') arm)
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hRound : nominal ≤ r := by
    change nominal ≤ torusMeshWidth b.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.1
  have hStrength : s ≤ gain / nominal ^ 2 :=
    div_le_div_of_nonneg_left hGain.le (sq_pos_of_pos (zero_lt_one.trans_le hNominal))
      (pow_le_pow_left₀ (zero_le_one.trans hNominal) hRound 2)
  have hs : 0 ≤ s := div_nonneg hGain.le (sq_nonneg _)
  obtain ⟨hZ, hMass, hSmall⟩ := hbNorm
  obtain ⟨hField, hPoisson⟩ := hSmall D s hs hStrength
  obtain ⟨j, hj, hLong⟩ := hbRetained mesh V hV hValid
  have hTerm₀ : 0 ≤ warmQuarterThermalReturnDensity b T' P := Finset.sum_nonneg fun _ _ ↦
    div_nonneg (mul_nonneg b.volume_pos.le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)) b.volume_pos.le
  have hMove : (1 - d) ^ 2 * (1 - 3 * d) ≤ (1 - δ) ^ 2 * (1 - 3 * δ) := by
    have hd₀ : 0 ≤ 1 - d := by linarith only [hdMax]
    exact mul_le_mul (pow_le_pow_left₀ hd₀ (by linarith only [hδd]) 2) (by linarith only [hδd])
      (by linarith only [hdMax]) (sq_nonneg _)
  have hFloor := hbReturn.2.2.1.trans (mul_le_mul_of_nonneg_right hMove hTerm₀)
  have hGap : θ ^ (3 / 2 : ℝ) + quota / 2 ≤
      quota + (1 - δ) ^ 2 * (1 - 3 * δ) * warmQuarterThermalReturnDensity b T' P := by
    linarith only [hFloor]
  have hμ : 0 ≤ μ := mul_nonneg (div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)
    v'.scatteringLength_pos.le
  refine warmQuarter_canonicalStaticFieldPressure_le_of_physicalQuarterInsertions b v' T' hm S
    hGain.le (hρ i) hμ hδ (hδ₁.trans (by norm_num)) hZ j P Q hiClock hbSupport hMass hGap
    hj hField hPoisson ?_ hLong
  intro n' hn'
  let A := b.withParticles j
  have hCast : ((n' + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast Nat.succ_le_of_lt hn'
  have hFug : μ * ((n' + 1 : ℕ) * T'.val⁻¹) ≤ 1 / 5 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCast (inv_nonneg.mpr T'.property.le)) hμ).trans hiFugacity
  have hmSmall : ρ i * (n' + 1 : ℕ) ≤ δ :=
    (mul_le_mul_of_nonneg_left hCast (hρ i).le).trans hMass
  obtain ⟨hFit, hWeight⟩ := warmQuarter_closedBathWeight_ge_half b v' T' S hGain.le (hρ i)
    hμ hδ hδ₁ hZ j n' hmSmall hFug hj (hPoisson n' hn')
  have hContact := warmQuarter_normalizedThermalBathLoss_le_of_halfWeight hWeight
    (hbBath mesh V hV hValid j hj n' hn' hFit)
  have hZB := wholePeriod_partition_pos_withParticles_le b v' T' hZ (Nat.le_of_lt_succ j.isLt)
  have hZS := wholePeriod_partition_pos_withParticles_le A v' T' hZB (Nat.sub_le A.particles (n' + 1))
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hVol : (volume : Measure (Torus b.side)).real D = (S.card : ℝ) * (r / 4) ^ 3 :=
    volume_real_coldProbeQuarterCells b.side hm S
  have hAVol : A.volume = b.volume := rfl
  have hA := warmQuarterCycleInsertion_loss_le_of_bath_and_self A v' T' hD hD s n' hZS
    (half_pos hδ).le (half_pos hδ).le (by simpa only [hVol, hAVol] using hContact)
    (hbSelf n' (Finset.mem_range.mpr hn'))
  simpa only [add_halves, hVol, hAVol] using hA

set_option maxHeartbeats 3000000 in
/-- The ordered negative pressure and the physical short-cycle moment give
the uniform warm long-occupation tail, with exponent proportional to the
number of sites times their fine width. -/
theorem exists_eventually_warmSelectedQuarterLongOccupationTail_of_pressure
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm margin : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hMargin : 0 < margin)
    (hPressure : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) margin b w τ S)) :
    ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterLongOccupationTail arm margin rate b w τ S) := by
  let C := 108 / rescaledKineticCoefficient
  have hC : 0 < C := div_pos (by norm_num) rescaledKineticCoefficient_pos
  let thermal := θ ^ (3 / 2 : ℝ)
  obtain ⟨gainShort, hShortGain, hMgf⟩ :=
    exists_eventually_scaledWarmShortProbeMoment v ρ T hρ hρ₀ hθ hθ₁ hWarm
      (C := 54) (by norm_num) hζ 1 hC.le (show 0 < margin / 8 by positivity)
  let βmin := (idealTemperature 1 * θ)⁻¹ / 2
  have hβmin : 0 < βmin := half_pos (inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ))
  let rate := (βmin / 64) * min (gain * (margin / 2)) (gainShort * (margin / 8))
  have hRate : 0 < rate := mul_pos (div_pos hβmin (by norm_num))
    (lt_min (mul_pos hGain (half_pos hMargin)) (mul_pos hShortGain (by positivity)))
  refine ⟨rate, hRate, ?_⟩
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  let β (i : ℕ) := scaledInverseTemperature 1 (τ i)
  obtain ⟨hNative, hScaled⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hPeriod := hNative.eventually_const_lt (half_lt_self (inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)))
  have hβ := hScaled.congr fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hScale : Tendsto (fun i ↦ u i * β i) atTop (𝓝 0) := by
    simpa only [β, Pi.mul_apply, zero_mul] using hu.mul hβ
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyWarmRoundedWitnesses at hPressure ⊢
  filter_upwards [hPressure, eventually_ge_atTop (1 : ℝ)] with nominal hnPressure hNominal
  filter_upwards [hnPressure, hMgf, hPart, hPeriod, hScale.eventually_lt_const (half_pos hArm),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal)] with i hiPressure hiMgf hiPart hiPeriod hiScale hiHealing
  have hBox := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiPressure, hiMgf, hiPart, hBox.eventually_gt_atTop (4 * densityDilationHealingLength v (hρ i))]
    with box hbPressure hbMgf hbPart hbSide
  intro b v' T' K mesh m r n L V hV hValid
  let μ := C * v'.scatteringLength
  let S := subperiodWitnessSites V hValid
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let k := sparseWholePeriodArmIndex v'.scatteringLength (scaledInverseTemperature 1 T') arm
  let Q := halfPieces k
  let mass := (S.card : ℝ) * (r / 4) ^ 3
  let field := gain / (T'.val * r ^ 2)
  let fieldShort := gainShort / (T'.val * r ^ 2)
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : r ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ _
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr : 0 < r := zero_lt_one.trans_le (hNominal.trans hRound.1)
  have hrK : r ≤ K := hRound.2.le.trans hiHealing
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hVol : (volume : Measure (Torus b.side)).real D = mass :=
    volume_real_coldProbeQuarterCells b.side hm S
  have hCover (x : Torus b.side) (hx : x ∈ D) :
      ∃ i : S, torusDistance b.side (torusMeshCenter b.side i.val) x ≤ 1 * r := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨jS, hxj'⟩ := mem_iUnion.mp hj
    change x ∈ _ at hxj'
    exact ⟨⟨j, jS⟩, (torusDistance_le_of_mem_coldProbeQuarterCell b.side hm j hxj').trans (by linarith only [hr])⟩
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hu₀ := v'.scatteringLength_pos
  have huK : v'.scatteringLength * K ^ 2 = 1 := by
    change v'.scatteringLength * (Real.sqrt v'.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu₀.le, mul_inv_cancel₀ hu₀.ne']
  have hNativeLe : T'.val⁻¹ ≤ scaledInverseTemperature 1 T' := by
    unfold scaledInverseTemperature densityLength
    simp only [Real.one_rpow, one_pow, one_mul, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr T'.property.le) (by linarith only [Real.pi_gt_three])
  have hClock := (sparseWholePeriodArmClock_duration_bounds hu₀ (scaledInverseTemperature_pos one_pos T') hArm
    hiScale.le).2
  have hQ : (Q : ℝ) * T'.val⁻¹ ≤ 4 * K ^ 2 := by
    calc
      _ ≤ (Q : ℝ) * (scaledInverseTemperature 1 T') :=
        mul_le_mul_of_nonneg_left hNativeLe (Nat.cast_nonneg _)
      _ = 2 * ((Q : ℝ) * (scaledInverseTemperature 1 T' / 2)) := by ring
      _ ≤ 2 * (arm / v'.scatteringLength) := mul_le_mul_of_nonneg_left hClock (by norm_num)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hu₀).mpr (by rw [show 4 * K ^ 2 * v'.scatteringLength = 4 by
          rw [mul_assoc, mul_comm (K ^ 2), huK, mul_one]]; linarith only [hArmHi])
  have hMu : μ * K ^ 2 ≤ C := by
    change (C * v'.scatteringLength) * K ^ 2 ≤ C
    rw [mul_assoc, huK, mul_one]
  have hZ : 0 < interactionPartitionFunction b v' T' := (hbPart 0 (Nat.zero_le _)).2.1
  have hShortScale := warmShortProbe_field_bounds T' hr hShortGain.le (le_refl gainShort)
  have hShort := hbMgf (fun i : S ↦ torusMeshCenter b.side i.val) hD hr hrK hbSide hGrowth hCover hMu
    Q hQ hShortScale.1 hShortScale.2
  rw [one_mul, hVol] at hShort
  have hf : 0 ≤ field := div_nonneg hGain.le (by positivity [T'.property])
  have hP := hbPressure mesh V hV hValid
  have hFieldEq : field * T'.val = gain / r ^ 2 := by
    dsimp only [field]
    field_simp [T'.property.ne', hr.ne']
  have hPress : canonicalStaticFieldPressure b v' T' (D.indicator 1) (-field * T'.val) ≤
      T'.val * (-field * ((thermal + margin) * mass)) := by
    rw [neg_mul, hFieldEq, show T'.val * (-field * ((thermal + margin) * mass)) =
      -(field * T'.val) * ((thermal + margin) * mass) by ring, hFieldEq]
    exact hP
  have hTail := canonicalLoop_real_longCycleProbeCount_lowerTail_of_pressure b v' T' hZ hD Q
    hf hShortScale.1 hPress hShort
  have hβ : βmin ≤ T'.val⁻¹ := hiPeriod.le
  have hCount : 0 ≤ (S.card : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hFast : rate * (S.card : ℝ) * r ≤ field * (margin * mass / 2) := by
    calc
      _ = ((βmin / 64) * min (gain * (margin / 2)) (gainShort * (margin / 8))) * ((S.card : ℝ) * r) := by
        dsimp only [rate]; ring
      _ ≤ (T'.val⁻¹ / 64) * (gain * (margin / 2)) * ((S.card : ℝ) * r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hβ (by norm_num)) (min_le_left _ _)
            (by positivity) (by positivity [T'.property])) hCount
      _ = _ := by dsimp only [field, mass]; field_simp [T'.property.ne', hr.ne']; ring
  have hSlow : rate * (S.card : ℝ) * r ≤ fieldShort * (margin * mass / 8) := by
    calc
      _ = ((βmin / 64) * min (gain * (margin / 2)) (gainShort * (margin / 8))) * ((S.card : ℝ) * r) := by
        dsimp only [rate]; ring
      _ ≤ (T'.val⁻¹ / 64) * (gainShort * (margin / 8)) * ((S.card : ℝ) * r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hβ (by norm_num)) (min_le_right _ _)
            (by positivity) (by positivity [T'.property])) hCount
      _ = _ := by dsimp only [fieldShort, mass]; field_simp [T'.property.ne', hr.ne']; ring
  refine hTail.trans ?_
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [hFast]))
    (Real.exp_le_exp.mpr (by linarith only [hSlow]))

end
end BoseEinstein

import BoseEinstein.WarmQuarterOrderedBathActivity
import BoseEinstein.WarmQuarterThermalCutoffNormalization
import BoseEinstein.SparseProbeWholePeriodClock
import BoseEinstein.ColdNativeOrderedPressureFromCoarse

/-! Ordered warm pressure from retained long roots and thermal bath contacts. -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic
open private warmQuarter_scaledInverseTemperature_densityDilation from BoseEinstein.WarmQuarterPoissonNormalization

noncomputable section

/-- The long quota on the half-open targets under a maximizing sector of
the same field. The growing cutoff uses the actual rounded warm arm clock. -/
def WarmRoundedQuarterLongSupply (gain arm quota : ℝ) (b : Box) (v : Interaction)
    (T : Temperature) (μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let w := sparseProbeQuarterField b.side S gain
  let k := sparseWholePeriodArmIndex v.scatteringLength (scaledInverseTemperature 1 T) arm
  ∃ j : Fin (b.particles + 1),
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j ∧
    let B := b.withParticles j
    ENNReal.ofReal (quota * (S.card : ℝ) * (r / 4) ^ 3) ≤
      (∫⁻ p, ((canonicalTerminalLongLabels B (sparseProbeRegion b.side S (1 / 4)) (halfPieces k) p).card : ℝ≥0∞)
        ∂canonicalStaticFieldTiltedLaw B v T w (-1))

/-- The actual local thermal bath contact loss, weighted by the bath
sector of each restored short cycle. -/
def WarmRoundedQuarterWeightedBathBudget (gain tolerance : ℝ) (P : ℕ)
    (b : Box) (v : Interaction) (T : Temperature) (μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let s := gain / r ^ 2
  let w := sparseProbeQuarterField b.side S gain
  ∀ (j : Fin (b.particles + 1)),
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    ∀ n < P, n + 1 ≤ j.val →
      let B := b.withParticles j
      let j' : Fin (b.particles + 1) := ⟨j.val - (n + 1), (Nat.sub_le _ _).trans_lt j.isLt⟩
      ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j') *
        warmQuarterCycleProposalLaw B v T D s n (warmQuarterThermalBathContactLoss B v T D n) ≤
          ENNReal.ofReal (((S.card : ℝ) * (r / 4) ^ 3 / b.volume) * tolerance)

/-- The repulsive pressure cap at the native quarter scale. -/
def WarmRoundedQuarterNegativePressure (gain thermal margin : ℝ) (b : Box)
    (v : Interaction) (T : Temperature) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  canonicalStaticFieldPressure b v T (D.indicator 1) (-(gain / r ^ 2)) ≤
    -(gain / r ^ 2) * ((thermal + margin) * ((S.card : ℝ) * (r / 4) ^ 3))

/-- A uniform linear dilute bound on the weighted physical thermal bath
loss supplies every prescribed fixed-cutoff contact tolerance. -/
theorem eventually_roundedWarmQuarterWeightedBathBudget_of_linear
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (base : ℕ) (ζ gain : ℝ) (P : ℕ)
    {C tolerance : ℝ} (hTolerance : 0 < tolerance)
    (hLinear : EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ μ _ S ↦
      WarmRoundedQuarterWeightedBathBudget gain (C * w.scatteringLength) P b w τ μ S)) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ μ _ S ↦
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
  unfold EventuallyColdRoundedWitnesses at hLinear ⊢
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
theorem eventually_roundedWarmQuarterNegativePressure_of_retainedAndThermalBath
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain arm quota : ℝ}
    (hGain : 0 < gain) (hArm : 0 < arm) (hQuota : 0 < quota)
    (hRetained : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S))
    (hBath : ∀ (P : ℕ) (tolerance : ℝ), 0 < tolerance →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ WarmRoundedQuarterWeightedBathBudget gain tolerance P b w τ μ S)) :
    EventuallyColdRoundedWitnesses v ρ T hρ base ζ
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
  unfold EventuallyColdRoundedWitnesses at hRetained hBath' ⊢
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

end
end BoseEinstein

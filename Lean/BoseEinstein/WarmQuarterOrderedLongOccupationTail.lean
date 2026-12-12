import BoseEinstein.WarmQuarterOrderedNegativePressure
import BoseEinstein.CanonicalPhysicalWarmShortProbeMoment
import BoseEinstein.CanonicalWarmShortProbeFiniteSites
import BoseEinstein.SparseProbeQuarterFieldEnvelope

/-! Long occupation on the same physical quarter probes and warm clock. -/

namespace BoseEinstein

open Classical Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Topology
open private warmQuarter_scaledInverseTemperature_densityDilation from BoseEinstein.WarmQuarterPoissonNormalization

noncomputable section

/-- A lower tail for the original canonical long-cycle occupation of all
quarter cells on a balanced witness. -/
def WarmRoundedQuarterLongOccupationTail (arm margin rate : ℝ) (b : Box)
    (v : Interaction) (T : Temperature) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let Q := halfPieces (sparseWholePeriodArmIndex v.scatteringLength (scaledInverseTemperature 1 T) arm)
  (canonicalLoopMeasure b v T).real {p | canonicalLongCycleProbeCount b T D Q p ≤
    (margin / 4) * ((S.card : ℝ) * (r / 4) ^ 3)} ≤ 2 * Real.exp (-rate * (S.card : ℝ) * r)

set_option maxHeartbeats 3000000 in
/-- The ordered negative pressure and the physical short-cycle moment give
the uniform warm long-occupation tail, with exponent proportional to the
number of sites times their fine width. -/
theorem exists_eventually_roundedWarmQuarterLongOccupationTail_of_pressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm margin : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hMargin : 0 < margin)
    (hPressure : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) margin b w τ S)) :
    ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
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
  unfold EventuallyColdRoundedWitnesses at hPressure ⊢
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

/-- The retained long quota and a uniform linear thermal contact loss give
the original long-occupation tail after the three physical limits. -/
theorem exists_eventually_roundedWarmQuarterLongOccupationTail_of_retainedAndLinearBath
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm quota : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hQuota : 0 < quota)
    (hRetained : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S))
    (hLinear : ∀ P : ℕ, ∃ C : ℝ, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterWeightedBathBudget gain (C * w.scatteringLength) P b w τ μ S)) :
    ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  have hPressure := eventually_roundedWarmQuarterNegativePressure_of_retainedAndThermalBath
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain hArm hQuota hRetained (fun P tol hTol ↦ by
      obtain ⟨_, h⟩ := hLinear P
      exact eventually_roundedWarmQuarterWeightedBathBudget_of_linear v ρ T hρ hρ₀ base ζ gain P hTol h)
  exact exists_eventually_roundedWarmQuarterLongOccupationTail_of_pressure v ρ T hρ hρ₀
    hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi (half_pos hQuota) hPressure

end
end BoseEinstein

import BoseEinstein.SelectedLowerExchangeComparison
import BoseEinstein.ExchangeFillingManyChartLowerUniformCosts
import BoseEinstein.ExchangeFillingManyChartLowerBoundedCenteredAverage
import BoseEinstein.ExchangeFillingManyChartLowerInputSecondMoment

/-! The simultaneous bounded lower exchange on the exact mesh. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal

open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean
open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Realize the exact selected lower comparison with uniform measured
kinetic and discarded-number costs on the original bounded input. -/
theorem exists_selectedBoundedLowerExchangeComparison {A rangeFactor : ℝ} (hA : 0 ≤ A) (hRangeFactor : 1 ≤ rangeFactor) :
    ∃ kineticCap ≥ (0 : ℝ), ∀ {D : ℝ} {b : Box} (a : BoundedRepulsion) (T : Temperature) {K μ slope : ℝ}
    (_ : CanonicalExchangeCoarseUpper D b (.bounded a) T K μ) (_ : 0 ≤ D)
    (_ : 0 < K) (_ : 2 * K ≤ b.side.val) {p : ℕ} (hp : 0 < p)
    (C : Finset (Child p)), C.Nonempty → K ≤ torusMeshWidth b.side p →
    let u := a.scatteringLength
    let β := T.val⁻¹ / rescaledKineticCoefficient
    let hβ := div_pos (inv_pos.mpr T.property) rescaledKineticCoefficient_pos
    a.range ≤ rangeFactor * u → u * K ^ 2 = 1 → u ≤ β → 3 * (rangeFactor * u) ≤ K / 8 →
    slope + u ^ 2 ≤ rescaledKineticCoefficient * μ →
    (∀ n, 0 < interactionPartitionFunction (b.withParticles n) (.bounded a) T →
      rescaledKineticCoefficient * canonicalFreeEnergy b (.bounded a) T +
        slope * ((n : ℝ) - b.particles) - u ^ 2 * |(n : ℝ) - b.particles| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles n) (.bounded a) T) →
    ∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.bounded a)),
    let E := U.canonicalExchangeExcess T μ
    0 ≤ E → E ≤ (C.card : ℝ) * K →
    let M : SideLength := ⟨torusMeshWidth b.side p, div_pos b.side.property (Nat.cast_pos.mpr hp)⟩
    ∀ trial : FockSpectralTrial M (.bounded a), trial.translationInvariantSpatialMeans →
    Summable trial.weightedSectorEnergy →
    Summable (fun n ↦ trial.numberWeight n * (n : ℝ) ^ 2) →
    trial.meanParticles / M.val ^ 3 ≤ A →
    let D' := 2752 * D
    let shell := (1134 * D' + 378 * A) * ((C.card : ℝ) * M.val ^ 2 * K) + D' * (E / u)
    let coarseCount := ∫ X, (localNumber (exchangeCoarseMeshRegion b.side C) X : ℝ) ∂U.exchangePositionMeasure
    Nonempty (SelectedLowerExchangeComparison (β := β) hβ trial C.card u slope
      (rescaledKineticCoefficient * E) shell coarseCount (28 * D' + A) kineticCap (108 * Real.pi * A * rangeFactor ^ 3)) := by
  obtain ⟨kineticCap, hCap, hKinetic⟩ := exists_uniform_nativeGibbsLowerKineticCharge_scaled_le hA
    (rangeFactor := rangeFactor) (zero_le_one.trans hRangeFactor)
  refine ⟨kineticCap, hCap, ?_⟩
  intro D b a T K μ slope hUpper hD hK hSide p hp C hC hH u β hβ hRange hScale huβ hSmall hμ hSupport
    j U E hE hBudget M trial hStat hInputE hInputN hDen D' shell coarseCount
  let F := nativeLowerExchangeMeshFamily b.side hp C hK
  let vIn : Option C → Interaction := fun _ ↦ .bounded a
  let input := nativeGibbsLowerBoundedCanonicalFactors (C := C) a U trial
  let w : C → BoundedRepulsion := fun _ ↦ a
  let κ := rescaledKineticCoefficient
  let _ : MeasurableSpace C := ⊤
  let _ : MeasurableSingletonClass C := ⟨fun _ ↦ by trivial⟩
  let _ : Nonempty C := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have hCanon := nativeLowerExchangeMeshFamily_isCanonicalLower b.side hp C hK
  have hu : 0 < u := a.scatteringLength_pos
  let r := rangeFactor * u
  have hr : 0 < r := mul_pos (zero_lt_one.trans_le hRangeFactor) hu
  have hrL : 6 * r < b.side.val := by linarith only [hSmall, hSide, hK]
  have hrM : 6 * r < M.val := by linarith only [hSmall, hH, hK]
  have hd : a.range ≤ K / 2 := by linarith only [hRange, hSmall, hK]
  have hdr : a.range ≤ 2 * r := by linarith only [hRange, hr]
  have hN := summable_nativeGibbsTotalCount_sq b.side M vIn input (fun s ↦ by
    cases s
    · exact U.asFockTrial_summable_numberWeight_sq
    · exact hInputN)
  have hZ (c : C) : (input (some c)).translationInvariantSpatialMeans := hStat
  have hDen' (c : C) : (input (some c)).meanParticles / M.val ^ 3 ≤ A := hDen
  have hCharge := F.summable_nativeGibbsLowerKineticCharge vIn input hK hCanon hr hrL hrM hSmall
    hZ (fun _ ↦ A) (fun _ ↦ hA) hDen'
  let Tβ : Temperature := ⟨(β * κ)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  have hT : Tβ = T := by
    apply Subtype.ext
    change (T.val⁻¹ / κ * κ)⁻¹ = T.val
    rw [div_mul_cancel₀ _ rescaledKineticCoefficient_pos.ne', inv_inv]
  have hSupport' (n : ℕ) (_hn : 0 < F.nativeGibbsLowerArmNumberMass vIn input M.val K r none n) :
      κ * canonicalFreeEnergy b (.bounded a) T + slope * ((n : ℝ) - b.particles) -
        u ^ 2 * |(n : ℝ) - b.particles| ≤ κ * canonicalFreeEnergy ⟨n, b.side⟩ (.bounded a) Tβ := by
    rw [hT]
    exact hSupport n (boundedPartitionFunction_pos (b.withParticles n) a T)
  have hExcess :
      (κ * U.energy - U.entropy / β) - κ * canonicalFreeEnergy b (.bounded a) T +
        (κ * μ) * ((b.particles : ℝ) - (j.val : ℝ)) ≤ κ * E := by
    have hEq := U.rescaledActiveQuarterExcess_eq T μ
    change U.asFockTrial.rescaledFreeEnergy (β := β) hβ - κ * canonicalFreeEnergy b (.bounded a) T +
      (κ * μ) * ((b.particles : ℝ) - (j.val : ℝ)) = κ * E at hEq
    rw [SectorSpectralTrial.asFockTrial_rescaledFreeEnergy] at hEq
    change (κ * (U.energy - (β * κ)⁻¹ * U.entropy)) - κ * canonicalFreeEnergy b (.bounded a) T +
      (κ * μ) * ((b.particles : ℝ) - (j.val : ℝ)) = κ * E at hEq
    have hE' : κ * ((β * κ)⁻¹ * U.entropy) = U.entropy / β := by
      have hκ : κ ≠ 0 := rescaledKineticCoefficient_pos.ne'
      field_simp [hβ.ne', hκ]
    rw [mul_sub, hE'] at hEq
    exact hEq.le
  let localCount := (∫⁻ z, localExchangePositionCount F.physicalChartUnion z
    ∂U.asFockTrial.exchangePositionMeasure).toReal + (C.card : ℝ) * trial.meanParticles
  obtain ⟨out, average, _, hNumber, _, hAverageE, hAverageN, hBalance⟩ :=
    F.exists_nativeGibbsLower_boundedCenteredAuxiliaryAverage_le a U trial (localCount := localCount)
      hK hCanon hr hrL hd hdr hβ hu huβ
      (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) hμ w hInputE hN hCharge (by simp only [localCount, Fintype.card_coe, le_refl])
      hSupport' hExcess (p := idealContinuumLogPressure β / β)
  have hScreen := nativeLowerExchangeMeshFamily_screenPopulation_le hUpper hD hK hSide hp C hH j U hE
  have hScreen' : (F.nativeGibbsLowerScreenCollarPopulation vIn input K).toReal ≤
      1134 * D' * ((C.card : ℝ) * M.val ^ 2 * K) + D' * (E / u) := by
    change (∑ c : C, ∫⁻ z, localExchangePositionCount
      (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) M.val K) z
        ∂U.asFockTrial.exchangePositionMeasure).toReal ≤ _
    rw [ENNReal.toReal_sum (fun c _ ↦ (lintegral_fockPositionCount_lt_top U.asFockTrial _
      (measurableSet_exchangeFillingNativeLowerScreenRegion _ _ _)).ne)]
    exact hScreen
  have hExtra : 0 ≤ 378 * A * (C.card : ℝ) * M.val ^ 2 * K := by positivity
  have hShell : (F.nativeGibbsLowerScreenCollarPopulation vIn input K).toReal +
      378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K ≤ shell := by
    simp only [Fintype.card_coe]
    unfold shell
    linarith only [hScreen', show (1134 * D' + 378 * A) * ((C.card : ℝ) * M.val ^ 2 * K) =
      1134 * D' * ((C.card : ℝ) * M.val ^ 2 * K) + 378 * A * (C.card : ℝ) * M.val ^ 2 * K by ring]
  have hDiscardShell : (F.nativeGibbsLowerScreenCollarPopulation vIn input K).toReal ≤ shell :=
    (le_add_of_nonneg_right (by simpa only [Fintype.card_coe] using hExtra)).trans hShell
  let screenCost := κ * ∑' x : GibbsProductIndex b.side M vIn input,
    (∏ s, (input s).fullSpectralWeight (x s)) * (F.nativeGibbsLowerKineticCharge vIn input M.val K r x).toReal
  let discard := ∑ c : C, (out (some (c, true))).meanParticles
  have hKin := hKinetic F vIn input (r := r) (u := u) hK hH hCanon hr le_rfl hScale hrL hrM hSmall hZ hDen' hShell
  have hDiscard := F.sum_nativeGibbsLowerDiscardMean_scaled_le_of_rangeFactor vIn input (r := r) (u := u)
    (rangeFactor := rangeFactor) hK hCanon hr le_rfl hSmall
    hZ hA hDen' hDiscardShell (fun c ↦ .bounded (w c)) (fun c ↦ out (some (c, true))) (fun c ↦ hNumber (some (c, true)))
  have hPop := (nativeLowerExchangeMeshFamily_populationAndCollar_of_coarseUpper hUpper hD hK hSide
    hp C hH j U hE hBudget hScale trial hStat hA hDen).1
  have hAuxN : 0 ≤ trial.meanParticles :=
    tsum_nonneg (fun n ↦ mul_nonneg (trial.numberWeight_nonneg n) (Nat.cast_nonneg _))
  have hCoarse : coarseCount = (∫⁻ z, localExchangePositionCount F.physicalChartUnion z
      ∂U.asFockTrial.exchangePositionMeasure).toReal := by
    have hChart : MeasurableSet F.physicalChartUnion :=
      MeasurableSet.iUnion fun c ↦ measurableSet_localExchangeCell _ _ _
    rw [U.toReal_lintegral_asFockTrial_positionCount_eq hChart]
    exact (U.integral_localNumber_congr_ae (lowerExchangeMeshRegion_ae_eq b.side hp C)).symm
  have hGap := nativeLowerExchangeMeshFamily_averageCountGap_le hUpper hD hK hSide hp C hH j U hE r hA
    vIn input rfl hZ hDen' (fun _ ↦ .bounded a) (fun c ↦ out (some (c, false)))
    (fun c ↦ hNumber (some (c, false))) ((C.card : ℝ) * average.meanParticles)
    (by simpa only [Fintype.card_coe] using hAverageN)
  have hGap' : |(C.card : ℝ) * average.meanParticles - coarseCount| ≤ shell := by
    refine hGap.trans ?_
    have hS : 0 ≤ (C.card : ℝ) * M.val ^ 2 * K := by positivity
    have hD' : 0 ≤ D' := mul_nonneg (by norm_num) hD
    have h := mul_le_mul_of_nonneg_right
      (show 378 * (D' + A) ≤ 1134 * D' + 378 * A by linarith only [hD']) hS
    exact add_le_add h le_rfl
  refine ⟨⟨average, hAverageE, localCount, screenCost, discard, ?_, ?_, hPop, ?_, hKin, hDiscard, hGap', ?_⟩⟩
  · exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) hAuxN)
  · exact Finset.sum_nonneg (fun c _ ↦ tsum_nonneg
      (fun n ↦ mul_nonneg ((out (some (c, true))).numberWeight_nonneg n) (Nat.cast_nonneg _)))
  · rw [hCoarse]
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hAuxN)).trans hPop
  · simpa only [exchangeDiscardPressureBound, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range] using hBalance

end
end BoseEinstein

import BoseEinstein.WarmSelectedNativeLowerPopulation
import BoseEinstein.ExchangeFillingManyChartLowerScreenCover
import BoseEinstein.ExchangeFillingManyChartLowerOutputNumber

/-! The measured input screen and output count gap at the selected lower charts. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal

open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean

noncomputable section

/-- The true six-width screening regions cost a surface count on the
original canonical position law, with one coarse allowance for their union. -/
theorem nativeLowerExchangeMeshFamily_screenPopulation_le
    {D : ℝ} {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (hUpper : CanonicalExchangeCoarseUpper D b v T K μ) (hD : 0 ≤ D) (hK : 0 < K)
    (hSide : 2 * K ≤ b.side.val) {p : ℕ} (hp : 0 < p) (C : Finset (Child p))
    (hH : K ≤ torusMeshWidth b.side p) (j : Fin (b.particles + 1))
    (U : SectorSpectralTrial (b.withParticles j) v) (hE : 0 ≤ U.canonicalExchangeExcess T μ) :
    let F := nativeLowerExchangeMeshFamily b.side hp C hK
    let H := torusMeshWidth b.side p
    let D' := 2752 * D
    (∑ c : C, (∫⁻ z, localExchangePositionCount
      (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z ∂U.asFockTrial.exchangePositionMeasure).toReal) ≤
      1134 * D' * ((C.card : ℝ) * H ^ 2 * K) + D' * (U.canonicalExchangeExcess T μ / v.scatteringLength) := by
  intro F H D'
  have hKL : K ≤ b.side.val := (by linarith only [hK] : K ≤ 2 * K).trans hSide
  obtain ⟨G, hCard, hCover⟩ := F.exists_lowerScreenTorusGridCover 0 hK hH
  let Q (c : C) := exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K
  let W := ⋃ k ∈ G, localExchangeCell b.side (localTorusPositionProject b.side (localGridOrigin 0 K k)) K
  have hQ (c : C) : MeasurableSet (Q c) := measurableSet_exchangeFillingNativeLowerScreenRegion _ _ _
  have hW : MeasurableSet W := MeasurableSet.biUnion G.countable_toSet fun _ _ ↦ measurableSet_localExchangeCell _ _ _
  have hSub (c : C) : Q c ⊆ W := by
    intro x hx
    obtain ⟨k, hk, h⟩ := hCover c x hx
    rw [localTorusPositionProject_image_halfOpenCube _ _ hKL] at h
    exact mem_iUnion₂.mpr ⟨k, hk, h⟩
  have hCell (c : C) : Q c ⊆ localExchangeCell b.side (F.physicalOrigin c) (F.H c) := by
    intro x hx t ht
    have h := hx.1 t ht
    change 0 ≤ localExchangeLift b.side (F.physicalOrigin c) x t ∧
      localExchangeLift b.side (F.physicalOrigin c) x t < 0 + H
    exact ⟨by linarith only [h.1, hK], by linarith only [h.2, hK]⟩
  have hPoint (z : CoherentPositionConfiguration (Torus b.side)) :
      (∑ c : C, localExchangePositionCount (Q c) z) ≤ localExchangePositionCount W z := by
    unfold localExchangePositionCount
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : ∃ c, z.2 i ∈ Q c
    · obtain ⟨c, hc⟩ := h
      rw [Finset.sum_eq_single c, indicator_of_mem hc, indicator_of_mem (hSub c hc)]
      · intro d _ hd
        exact indicator_of_notMem (fun hD ↦ Set.disjoint_left.mp (F.physicalDisjoint hd) (hCell d hD) (hCell c hc)) _
      · simp
    · have hZero (c : C) : (Q c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i) = 0 :=
        indicator_of_notMem (fun hc ↦ h ⟨c, hc⟩) _
      simp only [hZero, Finset.sum_const_zero, zero_le]
  have hEach (c : C) : (∫⁻ z, localExchangePositionCount (Q c) z ∂U.asFockTrial.exchangePositionMeasure) ≠ ⊤ :=
    (lintegral_fockPositionCount_lt_top U.asFockTrial (Q c) (hQ c)).ne
  have hMean := hUpper.healingChartCount hD hK hSide j U hE 0 G
  have hVolume : (G.card : ℝ) * K ^ 3 ≤ 1134 * ((C.card : ℝ) * H ^ 2 * K) := by
    change (G.card : ℝ) ≤ 1134 * (Fintype.card C : ℝ) * (H / K) ^ 2 at hCard
    have h := mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)
    simp only [Fintype.card_coe] at h
    refine h.trans_eq ?_
    field_simp [hK.ne']
  calc
    _ = (∑ c : C, ∫⁻ z, localExchangePositionCount (Q c) z ∂U.asFockTrial.exchangePositionMeasure).toReal :=
      (ENNReal.toReal_sum (fun c _ ↦ hEach c)).symm
    _ ≤ (∫⁻ z, localExchangePositionCount W z ∂U.asFockTrial.exchangePositionMeasure).toReal := by
      apply ENNReal.toReal_mono (lintegral_fockPositionCount_lt_top U.asFockTrial W hW).ne
      rw [← lintegral_finsetSum _ (fun c _ ↦ measurable_localExchangePositionCount (hQ c))]
      exact lintegral_mono hPoint
    _ ≤ D' * ((G.card : ℝ) * K ^ 3 + U.canonicalExchangeExcess T μ / v.scatteringLength) := by
      rw [U.toReal_lintegral_asFockTrial_positionCount_eq hW]
      exact hMean
    _ ≤ _ := by
      have hD' : 0 ≤ D' := mul_nonneg (by norm_num) hD
      refine (mul_le_mul_of_nonneg_left (add_le_add hVolume (le_refl (a := U.canonicalExchangeExcess T μ / v.scatteringLength))) hD').trans_eq ?_
      ring

end
end BoseEinstein

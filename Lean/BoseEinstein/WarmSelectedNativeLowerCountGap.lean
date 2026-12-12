import BoseEinstein.WarmSelectedNativeLowerMeasuredBudget

/-! The true output count gap on the original selected coarse region. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal

noncomputable section

/-- The number error of the actual native auxiliary average is measured
against the original coarse chart union, with a surface-size allowance. -/
theorem nativeLowerExchangeMeshFamily_averageCountGap_le
    {D : ℝ} {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (hUpper : CanonicalExchangeCoarseUpper D b v T K μ) (hD : 0 ≤ D) (hK : 0 < K)
    (hSide : 2 * K ≤ b.side.val) {p : ℕ} (hp : 0 < p) (C : Finset (Child p))
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (hH : K ≤ torusMeshWidth b.side p) (j : Fin (b.particles + 1))
    (U : SectorSpectralTrial (b.withParticles j) v) (hE : 0 ≤ U.canonicalExchangeExcess T μ)
    (r : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    let M : SideLength := ⟨torusMeshWidth b.side p, div_pos b.side.property (Nat.cast_pos.mpr hp)⟩
    let F := nativeLowerExchangeMeshFamily b.side hp C hK
    let D' := 2752 * D
    ∀ (vIn : Option C → Interaction)
      (inputs : ∀ i, FockSpectralTrial (inputSpeciesSide b.side M i) (vIn i)),
      (inputs none).exchangePositionMeasure = U.asFockTrial.exchangePositionMeasure →
      (∀ c : C, (inputs (some c)).translationInvariantSpatialMeans) →
      (∀ c : C, (inputs (some c)).meanParticles / M.val ^ 3 ≤ A) →
      ∀ (vOut : C → Interaction) (out : ∀ c, FockSpectralTrial M (vOut c)),
      (∀ c n, (out c).numberWeight n = F.nativeGibbsLowerArmNumberMass vIn inputs M.val K r (some (c, false)) n) →
      ∀ outputCount : ℝ, outputCount = ∑ c, (out c).meanParticles →
      |outputCount -
        (∫ X, (localNumber (exchangeCoarseMeshRegion b.side C) X : ℝ) ∂U.exchangePositionMeasure)| ≤
        378 * (D' + A) * ((C.card : ℝ) * M.val ^ 2 * K) +
          D' * (U.canonicalExchangeExcess T μ / v.scatteringLength) := by
  intro M F D' vIn inputs hInput hStat hDensity vOut out hNumber outputCount hOutput
  let _ : IsProbabilityMeasure U.exchangePositionMeasure :=
    instIsProbabilityMeasureConfigurationExchangePositionMeasure U
  have hD' : 0 ≤ D' := mul_nonneg (by norm_num) hD
  have hKL : K ≤ b.side.val := (by linarith only [hK] : K ≤ 2 * K).trans hSide
  have hCanon := nativeLowerExchangeMeshFamily_isCanonicalLower b.side hp C hK
  have hRead (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) :
      (∫⁻ X, localExchangePositionCount Q X ∂(inputs none).exchangePositionMeasure).toReal =
        ∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure := by
    rw [hInput]
    exact U.toReal_lintegral_asFockTrial_positionCount_eq hQ
  have hSum := sum_nativeGibbsLowerLiveMeanParticles_gap_le_of_canonical_coarse
    (b := b.withParticles j) F U vIn inputs hRead 0 hK hH hKL hCanon hD' hA r hStat hDensity vOut out
    (fun c n ↦ (hNumber c n).trans (F.nativeGibbsLowerArmNumberMass_eq_fiber vIn inputs M.val K r _ n))
    (hUpper.healingChartCount hD hK hSide j U hE 0)
  let Q (c : C) := localExchangeCell b.side (F.physicalOrigin c) M.val
  have hQ (c : C) : MeasurableSet (Q c) := measurableSet_localExchangeCell _ _ _
  have hDisjoint : Pairwise (fun c d ↦ Disjoint (Q c) (Q d)) := fun _ _ h ↦ F.physicalDisjoint h
  let x (c : C) := ∫ X, (localNumber (Q c) X : ℝ) ∂U.exchangePositionMeasure
  have hCount : (∫ X, (localNumber (exchangeCoarseMeshRegion b.side C) X : ℝ) ∂U.exchangePositionMeasure) =
      ∑ c, x c := by
    have hAE : (⋃ c : C, Q c) =ᵐ[(volume : Measure (Torus b.side))] exchangeCoarseMeshRegion b.side C :=
      lowerExchangeMeshRegion_ae_eq b.side hp C
    rw [← U.integral_localNumber_congr_ae hAE]
    simp_rw [localNumber_eq_sum Q hDisjoint, Nat.cast_sum]
    exact integral_finsetSum _ (fun c _ ↦ by
      have hMeas : Measurable (fun X : Configuration (b.withParticles j) ↦ (localNumber (Q c) X : ℝ)) :=
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber (hQ c))
      apply Integrable.of_bound hMeas.aestronglyMeasurable (j.val : ℝ)
      exact Eventually.of_forall fun X ↦ (Real.norm_of_nonneg (Nat.cast_nonneg _)).le.trans
        (Nat.cast_le.mpr ((localNumber_le_card (Q c) X).trans_eq (Fintype.card_fin _))))
  rw [hOutput, hCount, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa only [Q, x, Fintype.card_coe] using hSum)

end
end BoseEinstein

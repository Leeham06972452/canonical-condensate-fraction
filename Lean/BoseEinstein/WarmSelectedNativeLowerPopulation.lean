import BoseEinstein.WarmSelectedNativeLowerCount
import BoseEinstein.ExchangeFillingPopulationBudget
import BoseEinstein.ExchangeFillingNativeManyChartUpperRemoteNumber

/-! Surface and population estimates for the actual selected lower exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal

noncomputable section

/-- The native healing width gives the count bound on every Cartesian
grid union needed for the physical shell and screening estimates. -/
theorem CanonicalExchangeCoarseUpper.healingChartCount
    {D : ℝ} {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (hUpper : CanonicalExchangeCoarseUpper D b v T K μ) (hD : 0 ≤ D) (hK : 0 < K)
    (hSide : 2 * K ≤ b.side.val)
    (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) v)
    (hE : 0 ≤ U.canonicalExchangeExcess T μ) (base : Fin 3 → ℝ)
    (G : Finset (Fin 3 → ℤ)) :
    let Q := ⋃ k ∈ G, localExchangeCell b.side (localTorusPositionProject b.side (localGridOrigin base K k)) K
    (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) ≤
      (2752 * D) * ((G.card : ℝ) * K ^ 3 + U.canonicalExchangeExcess T μ / v.scatteringLength) := by
  obtain ⟨m, hm, hLo, hHi⟩ := exists_torusMeshWidth_between b.side (a := 8 * K)
    (by positivity) (by linarith only [hSide])
  have hWidth : K ≤ torusMeshWidth b.side m := by linarith only [hLo]
  have hWidth' : torusMeshWidth b.side m ≤ 2 * K := by linarith only [hHi]
  exact hUpper.integral_localNumber_chartUnion_le hD hK hm hWidth hWidth' j U hE G
    (fun k ↦ localTorusPositionProject b.side (localGridOrigin base K k))

/-- Both the complete population and the physical plus auxiliary collars
of the selected exact exchange are controlled by the common coarse upper estimate. -/
theorem nativeLowerExchangeMeshFamily_populationAndCollar_of_coarseUpper
    {D : ℝ} {b : Box} {v : Interaction} {T : Temperature} {K μ : ℝ}
    (hUpper : CanonicalExchangeCoarseUpper D b v T K μ) (hD : 0 ≤ D) (hK : 0 < K)
    (hSide : 2 * K ≤ b.side.val) {p : ℕ} (hp : 0 < p) (C : Finset (Child p))
    (hH : K ≤ torusMeshWidth b.side p)
    (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) v)
    (hE : 0 ≤ U.canonicalExchangeExcess T μ)
    (hSmall : U.canonicalExchangeExcess T μ ≤ (C.card : ℝ) * K)
    (hScale : v.scatteringLength * K ^ 2 = 1) {vAux : Interaction}
    (aux : FockSpectralTrial ⟨torusMeshWidth b.side p, div_pos b.side.property (Nat.cast_pos.mpr hp)⟩ vAux)
    (hStat : aux.translationInvariantSpatialMeans) {A : ℝ} (hA : 0 ≤ A)
    (hAux : aux.meanParticles / torusMeshWidth b.side p ^ 3 ≤ A) :
    let F := nativeLowerExchangeMeshFamily b.side hp C hK
    let H := torusMeshWidth b.side p
    let D' := 2752 * D
    let E := U.canonicalExchangeExcess T μ
    ((∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂U.asFockTrial.exchangePositionMeasure).toReal +
      (C.card : ℝ) * aux.meanParticles ≤ (28 * D' + A) * ((C.card : ℝ) * H ^ 3)) ∧
    ∀ {a b₀ : ℝ}, 0 ≤ a → b₀ ≤ 5 * K →
      (∫ X, (localNumber (exchangeFillingCollarRegion (Finset.univ : Finset C)
        b.side F.physicalOrigin H a b₀) X : ℝ) ∂U.exchangePositionMeasure) +
      ((C.card : ℝ) * ∫ z, (localExchangePositionCount (localExchangeLift _ 0 ⁻¹'
        canonicalExchangeCollar H a b₀) z).toReal ∂aux.exchangePositionMeasure) ≤
      378 * (D' + A) * ((C.card : ℝ) * H ^ 2 * K) + D' * (E / v.scatteringLength) := by
  intro F H D' E
  have hD' : 0 ≤ D' := mul_nonneg (by norm_num) hD
  have hKL : K ≤ b.side.val := (by linarith only [hK] : K ≤ 2 * K).trans hSide
  have hCount := hUpper.healingChartCount hD hK hSide j U hE 0
  have hRegion : exchangeFillingCoarseRegion (Finset.univ : Finset C) b.side F.physicalOrigin H =
      F.physicalChartUnion := by
    ext x
    simp only [exchangeFillingCoarseRegion, physicalChartUnion, mem_iUnion, Finset.mem_univ, iUnion_true]
    rfl
  have hCards : ((Finset.univ : Finset C).card : ℝ) = (C.card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_coe]
  constructor
  · have hCount' :=
      exchangeFilling_actualLocalInputCount_le U (Finset.univ : Finset C) 0 F.physicalOrigin _ aux
        hK hH hKL hD' v.scatteringLength_pos hScale (hCards.symm ▸ hSmall) hAux hCount
    have hMeas : MeasurableSet F.physicalChartUnion :=
      MeasurableSet.iUnion (fun c ↦ measurableSet_localExchangeCell _ _ _)
    rw [U.toReal_lintegral_asFockTrial_positionCount_eq hMeas]
    rwa [hRegion, hCards] at hCount'
  · intro a b₀ ha hb
    have hBound :=
      exchangeFilling_combinedCollarMean_le U (Finset.univ : Finset C) 0 F.physicalOrigin _ aux
        hStat hK hH hKL ha hb hD' hA hAux hCount
    rwa [hCards] at hBound

end
end BoseEinstein

import BoseEinstein.ExchangeCoarseUpperPhysicalGridCount

/-! The native chart counts read in the original canonical position law. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

private theorem integrable_exchangePositionMeasure_localMultipleCount
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v) {Q : Set (Torus b.side)}
    (hQ : MeasurableSet Q) :
    Integrable (fun X ↦ (localMultipleCount Q X : ℝ)) U.exchangePositionMeasure := by
  refine Integrable.of_bound (measurable_localMultipleCount_real hQ).aestronglyMeasurable b.particles ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (localMultipleCount_le_labels Q X).trans_eq (Fintype.card_fin b.particles)

/-- The sum of local chart plateau counts in the actual input density matrix
equals the refined physical mesh count appearing in the cold pressure bound. -/
theorem SectorSpectralTrial.exchangeUpperPhysicalChart_sum_localMultipleCount_eq
    {b : Box} {v : Interaction} (U : SectorSpectralTrial b v)
    {m n : ℕ} [NeZero m] (hn : 0 < n)
    {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hWidth : torusMeshWidth b.side m ≤ 2 * K)
    (cells : Finset (Child m)) :
    let d := torusMeshWidth b.side m
    let l := torusMeshWidth b.side (m * n)
    (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
      ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
    ∑ c ∈ cells, ∫ X, (∑ j ∈ localSubdivisionFinset n,
      (localMultipleCount (localExchangeLift b.side (exchangeUpperPhysicalChartCorner b.side K c) ⁻¹'
        exchangeUpperPlateauSubcell K d l j) X : ℝ)) ∂U.exchangePositionMeasure := by
  intro d l
  have hAc : U.exchangePositionMeasure ≪ (volume : Measure (Configuration b)) :=
    Measure.absolutelyContinuous_sum_left (fun _ ↦ withDensity_absolutelyContinuous _ _)
  have hChart (c : Child m) : Integrable (fun X : Configuration b ↦ ∑ j ∈ localSubdivisionFinset n,
      (localMultipleCount (localExchangeLift b.side (exchangeUpperPhysicalChartCorner b.side K c) ⁻¹'
        exchangeUpperPlateauSubcell K d l j) X : ℝ)) U.exchangePositionMeasure :=
    integrable_finsetSum _ (fun j _ ↦ integrable_exchangePositionMeasure_localMultipleCount U
      ((measurePreserving_localExchangeLift b.side (exchangeUpperPhysicalChartCorner b.side K c)).measurable
        (measurableSet_localHalfOpenCube _ _)))
  rw [← integral_finsetSum _ (fun i _ ↦
      integrable_exchangePositionMeasure_localMultipleCount U (measurableSet_torusMeshCell b.side i))]
  rw [← integral_finsetSum cells (fun c _ ↦ hChart c)]
  exact integral_congr_ae (hAc.ae_le
    (EventuallyEq.symm (exchangeUpperPhysicalChart_sum_localMultipleCount_ae_eq b hn hK hL hWidth cells)))

end
end BoseEinstein

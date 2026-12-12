import BoseEinstein.ExchangeCoarsePhysicalMesh

/-! Exact physical counts on translated healing grids. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- A set in the physical torus translated by the same vector as its grid. -/
def exchangeCoarseTranslatedRegion (L : SideLength) (z : Torus L) (Q : Set (Torus L)) : Set (Torus L) :=
  (fun x ↦ x - z) ⁻¹' Q

/-- Pull the original position law back to the standard grid coordinates. -/
def exchangeCoarseChartMeasure (L : SideLength) {ι : Type*} (z : Torus L)
    (ν : Measure (ι → Torus L)) : Measure (ι → Torus L) :=
  ν.map (fun X i ↦ X i - z)

theorem measurable_exchangeCoarseChartCoordinates (L : SideLength) {ι : Type*} (z : Torus L) :
    Measurable (fun X : ι → Torus L ↦ fun i ↦ X i - z) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub measurable_const

theorem isProbabilityMeasure_exchangeCoarseChartMeasure (L : SideLength) {ι : Type*} (z : Torus L)
    (ν : Measure (ι → Torus L)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (exchangeCoarseChartMeasure L z ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_exchangeCoarseChartCoordinates L z).aemeasurable).2 inferInstance

theorem measurableSet_exchangeCoarseTranslatedRegion (L : SideLength) (z : Torus L)
    {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    MeasurableSet (exchangeCoarseTranslatedRegion L z Q) :=
  (measurable_id.sub_const z) hQ

/-- The exact coarse count in chart coordinates is the count in the
translated physical region under the unchanged original law. -/
theorem integral_exchangeCoarseChartMeasure_localNumber (L : SideLength) {ι : Type*} [Fintype ι]
    (z : Torus L) (ν : Measure (ι → Torus L)) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    (∫ X, (localNumber Q X : ℝ) ∂exchangeCoarseChartMeasure L z ν) =
      ∫ X, (localNumber (exchangeCoarseTranslatedRegion L z Q) X : ℝ) ∂ν := by
  have hMeas : Measurable (fun X : ι → Torus L ↦ (localNumber Q X : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
  rw [exchangeCoarseChartMeasure, integral_map
    (measurable_exchangeCoarseChartCoordinates L z).aemeasurable hMeas.aestronglyMeasurable]
  rfl

/-- Multiple occupation, including its threshold, is preserved exactly by
the coordinate translation. -/
theorem integral_exchangeCoarseChartMeasure_localMultipleCount (L : SideLength) {ι : Type*} [Fintype ι]
    (z : Torus L) (ν : Measure (ι → Torus L)) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    (∫ X, (localMultipleCount Q X : ℝ) ∂exchangeCoarseChartMeasure L z ν) =
      ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z Q) X : ℝ) ∂ν := by
  have hMeas : Measurable (fun X : ι → Torus L ↦ (localMultipleCount Q X : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localMultipleCount hQ)
  rw [exchangeCoarseChartMeasure, integral_map
    (measurable_exchangeCoarseChartCoordinates L z).aemeasurable hMeas.aestronglyMeasurable]
  rfl

/-- A fixed-cover geometric enlargement charges at most a fixed multiple of
the coarse upper bound, uniformly in the mesh shift. -/
theorem exchangeCoarse_weightedEnlarged_le_of_coarse
    (L : SideLength) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (ν : Measure (ι → Torus L)) [IsProbabilityMeasure ν] (z : Torus L)
    (s : Finset (Child m)) {K u q E D : ℝ}
    (hK : 0 < K) (hWidth : K ≤ torusMeshWidth L m) (hWidth' : torusMeshWidth L m ≤ 2 * K)
    (hu : 0 < u) (hq : 0 ≤ q) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hCoarse : ∀ c : Finset (Child m),
      q * (∫ X, (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshRegion L c)) X : ℝ) ∂ν) ≤
        D * ((c.card : ℝ) * torusMeshWidth L m ^ 3 + q * E / u)) :
    q * (∫ X, (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshEnlarged L s K)) X : ℝ) ∂ν) ≤
      (2752 * D) * ((s.card : ℝ) * K ^ 3 + q * E / u) := by
  obtain ⟨cover, _, hCard, hCover⟩ := exists_exchangeCoarseMesh_cover L s hWidth
  have hLe := exchange_integral_localNumber_mono
    (measurableSet_exchangeCoarseTranslatedRegion L z (measurableSet_exchangeCoarseMeshEnlarged L s K))
    (measurableSet_exchangeCoarseTranslatedRegion L z (measurableSet_exchangeCoarseMeshRegion L cover))
    (preimage_mono hCover)
    (integrable_const (μ := ν) (1 : ℝ)) (Eventually.of_forall fun _ ↦ zero_le_one)
  simp only [mul_one] at hLe
  have hCard' : (cover.card : ℝ) ≤ 344 * (s.card : ℝ) := by exact_mod_cast hCard
  have hWidthPos : 0 ≤ torusMeshWidth L m := hK.le.trans hWidth
  have hPow : torusMeshWidth L m ^ 3 ≤ (2 * K) ^ 3 := pow_le_pow_left₀ hWidthPos hWidth' 3
  have hMass := mul_le_mul hCard' hPow (pow_nonneg hWidthPos _) (by positivity)
  have hEnergy : 0 ≤ q * E / u := by positivity
  calc
    _ ≤ q * (∫ X, (localNumber (exchangeCoarseTranslatedRegion L z (exchangeCoarseMeshRegion L cover)) X : ℝ) ∂ν) :=
      mul_le_mul_of_nonneg_left hLe hq
    _ ≤ D * ((cover.card : ℝ) * torusMeshWidth L m ^ 3 + q * E / u) := hCoarse cover
    _ ≤ D * ((344 * (s.card : ℝ)) * (2 * K) ^ 3 + q * E / u) :=
      mul_le_mul_of_nonneg_left (add_le_add hMass le_rfl) hD
    _ ≤ _ := by
      have h := mul_nonneg hD hEnergy
      nlinarith only [h]

end
end BoseEinstein

import BoseEinstein.ExchangeCoarseUpperNativeOneColor
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryCap

/-! Healing-scale upper hard-sphere exchange with a fixed microscopic screen. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Uniform local kinetic cost of the true upper Gibbs exchange for the
scale and ideal density relevant to the hard-sphere coarse pressure. -/
def hardSphereUpperCoarseKineticBound (ρCap B : ℝ) : Prop :=
  ∀ {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
    (s : SectorSpectralTrial b (.hardSphere a)) {K r : ℝ}, 0 < K → 0 < r → F.IsCanonicalUpper K →
    6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 → M.val = 24 * K →
    ∀ (w : BoundedRepulsion) (hb : 0 < b.particles) {β u : ℝ},
    0 < β → 0 < u → u * K ^ 3 = K → r ≤ u → massiveIdealBoxDensity M β u ≤ ρCap →
    ∀ {A : Set (Torus b.side)}, MeasurableSet A → F.physicalChartUnion ⊆ A →
    (∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * manyChartIdealUpperPureCost F K r s w hb j) ≤
      B * u * ((Fintype.card C : ℝ) * K ^ 3 + ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The one-color native hard-sphere witnesses at the rounded healing scale
use the actual original sector and the exact physical mesh count. -/
theorem exists_exchangeCoarseUpperNative_oneColor_of_uniformKinetic {βstar B S₀ : ℝ}
    (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S₀)
    (hKinetic : hardSphereUpperCoarseKineticBound (zetaThreeHalves * βstar ^ (-(3 / 2 : ℝ)) + 52 / βstar) B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a))
      (_hb : 0 < b.particles) (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
      {K : ℝ}, 1 ≤ K → 5 * K ≤ b.side.val → M.val = 24 * K → torusMeshWidth b.side p ≤ 2 * K →
      ∀ (cells : Finset (Child p)), cells.Nonempty →
      (∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K)) →
      a.val ≤ 1 / 64 → a.val * K ^ 3 = K → ∀ {β : ℝ} (hβ : 0 < β), βstar ≤ β → a.val ≤ β →
      ∀ {ref nref slope μ E : ℝ}, (b.particles : ℝ) ≤ nref → slope + a.val ^ 2 ≤ μ → 0 ≤ E → |slope| ≤ S₀ * a.val →
      (∀ k : ℕ, 0 < interactionPartitionFunction ⟨k, b.side⟩ (.hardSphere a)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩ →
        ref + slope * ((k : ℝ) - nref) - a.val ^ 2 * |(k : ℝ) - nref| ≤
          rescaledKineticCoefficient * canonicalFreeEnergy ⟨k, b.side⟩ (.hardSphere a)
            ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      rescaledKineticCoefficient * s.energy - s.entropy / β - ref + μ * (nref - b.particles) ≤ rescaledKineticCoefficient * E →
      let base : Fin 3 → ℝ := fun _ ↦ (M.val - torusMeshWidth b.side p) / 2
      let l := torusMeshWidth b.side (p * n)
      ∃ aux : Child p → FockSpectralTrial M (.bounded (hardSphereAuxiliaryComparison a.property)),
        (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
        (∑ i ∈ exchangeCoarseMeshRefinement hn cells, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
          ∑ i ∈ cells, (aux i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
        (∑ i ∈ cells, ((aux i).localGridPairEnergyMean base l (localSubdivisionFinset n) + (aux i).massiveReferenceDefect β a.val)) ≤
          D * (E + (cells.card : ℝ) * K + a.val * ∫ X, (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂s.exchangePositionMeasure) := by
  let ρCap := zetaThreeHalves * βstar ^ (-(3 / 2 : ℝ)) + 52 / βstar
  have hρCap : 0 ≤ ρCap := add_nonneg (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβstar.le _))
    (div_nonneg (by norm_num) hβstar.le)
  obtain ⟨D, hD, hOne⟩ := exists_exchangeCoarseUpperNative_oneColor_of_costs hβstar hB hS (R := 1) zero_le_one hρCap
  refine ⟨D, hD, ?_⟩
  intro b a s hb M p n _ hn K hK hL hM hWidth cells hCells hSep hSmallU hScale β hβ hβfloor huβ
    ref nref slope μ E hj hμ hE hSlope hSupport hExcess base l
  let u := a.val
  have hu : 0 < u := a.property
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hFit : 5 * K ≤ M.val := by linarith only [hK, hM]
  have hrL : 6 * u < b.side.val := by linarith only [hL, hK, hSmallU]
  have hrM : 6 * u < M.val := by linarith only [hM, hK, hSmallU]
  have hrSmall : 3 * u ≤ K / 16 := by linarith only [hK, hSmallU]
  have ha : a.val < 2 * u := by dsimp only [u]; linarith only [a.property]
  have hVol : 1 ≤ M.val ^ 3 * u := by
    rw [hM, mul_pow, mul_assoc, mul_comm (K ^ 3) u, hScale]
    nlinarith only [hK]
  have hρ := massiveIdealBoxDensity_nonneg_auxiliary M hβ hu
  have hCap := massiveIdealBoxDensity_le_auxiliaryCap hβstar M hβfloor hu hVol
  let w := hardSphereAuxiliaryComparison a.property
  refine hOne s hb M hn hK hL hFit hM hWidth cells hCells hSep hu hrL hrM hrSmall ha hβ hβfloor hu le_rfl
    huβ (hSmallU.trans (by norm_num)) hScale (by rw [one_mul]) hρ hCap w hj hμ hE hSlope hSupport hExcess ?_
  let C := {c // c ∈ cells}
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK₀ hL hFit hSep
  have hF : F.IsCanonicalUpper K := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells hK₀ hL hFit hSep
  have hSub := exchangeUpperCoarseNativeChartFamily_physicalChartUnion_subset_enlarged b.side M cells hK₀ hL hFit hSep
  have h := hKinetic F s hK₀ hu hF hrL hrM hrSmall hM w hb hβ hu hScale le_rfl hCap
    (measurableSet_exchangeCoarseMeshEnlarged b.side cells K) hSub
  simpa only [Fintype.card_coe] using h

end
end BoseEinstein

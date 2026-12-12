import BoseEinstein.ExchangeCoarseAuxiliaryColor
import BoseEinstein.ExchangeCoarseUpperPhysicalGridGeometry
import BoseEinstein.ExchangeFillingNativeManyChartUpperScreen

/-! The separated coarse cells furnish the actual simultaneous upper exchange charts. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- The canonical `5K` upper exchange cube fits inside the concentric
`24K` coarse box used to separate the copies of the auxiliary torus. -/
theorem exchangeUpperPhysicalChart_subset_coarseAuxiliaryBox
    (L : SideLength) {m : ℕ} (c : Child m) {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ L.val) :
    localExchangeCell L (exchangeUpperPhysicalChartCorner L K c) (5 * K) ⊆
      exchangeCoarseAuxiliaryBox L c K := by
  intro x hx j
  let a := exchangeUpperPhysicalChartCorner L K c
  let z := localExchangeLift L a x
  have hX : x = localExchangeProject L a z := (localExchangeProject_lift L a x).symm
  have hz := hx j (mem_univ j)
  change 0 ≤ z j ∧ z j < 0 + 5 * K at hz
  have hD : |z j - 5 * K / 2| ≤ 5 * K / 2 := abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hDiff : x j - torusMeshCenter L c j = (↑(z j - 5 * K / 2) : AddCircle L.val) := by
    rw [hX]
    change (↑(z j) : AddCircle L.val) +
      ↑(torusMeshWidth L m * ((c j).val : ℝ) - (5 * K - torusMeshWidth L m) / 2) -
      ↑(torusMeshWidth L m * ((c j).val + (1 / 2 : ℝ))) = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
    congr 1
    ring
  rw [dist_comm, dist_eq_norm, hDiff, (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2]
  · exact hD.trans (by linarith only [hK])
  · rw [abs_of_pos L.property]
    exact hD.trans (by linarith only [hL])

/-- The upper exchange chart family with the exact centers and rotation
angles for an independently colored group of physical coarse cells. -/
def exchangeUpperCoarseNativeChartFamily
    (L M : SideLength) {m : ℕ} (cells : Finset (Child m)) {K : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) :
    ExchangeFillingNativeChartFamily {c // c ∈ cells} L M where
  H := fun _ ↦ 5 * K
  margin := fun _ ↦ K / 2
  physicalOrigin := fun c ↦ exchangeUpperPhysicalChartCorner L K c.val
  auxiliaryOrigin := fun _ ↦ exchangeUpperAuxiliaryChartCorner M K
  angle := fun _ ↦ canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)
  physicalFits := fun _ ↦ hL
  auxiliaryFits := fun _ ↦ hM
  margin_pos := fun _ ↦ half_pos hK
  smooth_angle := fun _ ↦ contDiff_canonicalExchangeRotationAngle _ _ _
  support_angle := fun _ ↦ support_canonicalExchangeRotationAngle_subset (by linarith only [hK])
  physicalDisjoint := fun i j hij ↦ ((hSep i.val i.property j.val j.property
    (fun h ↦ hij (Subtype.ext h))).mono
      (exchangeUpperPhysicalChart_subset_coarseAuxiliaryBox L i.val hK hL)
      (exchangeUpperPhysicalChart_subset_coarseAuxiliaryBox L j.val hK hL))

theorem exchangeUpperCoarseNativeChartFamily_isCanonicalUpper
    (L M : SideLength) {m : ℕ} (cells : Finset (Child m)) {K : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) :
    (exchangeUpperCoarseNativeChartFamily L M cells hK hL hM hSep).IsCanonicalUpper K :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end
end BoseEinstein

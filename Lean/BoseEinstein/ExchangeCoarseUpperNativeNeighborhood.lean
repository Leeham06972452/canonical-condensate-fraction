import BoseEinstein.ExchangeCoarseUpperNativeChartFamily
import BoseEinstein.ExchangeFillingNativeManyChartUpperRemoteNumber

/-! The true simultaneous upper charts lie in the physical coarse neighborhoods. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal
noncomputable section

/-- The exact upper chart is contained in the concentric side-five-K
neighborhood of its physical mesh cell. -/
theorem exchangeUpperPhysicalChart_subset_coarseMeshNeighborhood
    (L : SideLength) {m : ℕ} (c : Child m) {K : ℝ} (hL : 5 * K ≤ L.val) :
    localExchangeCell L (exchangeUpperPhysicalChartCorner L K c) (5 * K) ⊆
      {x : Torus L | ∀ j : Fin 3, dist (torusMeshCenter L c j) (x j) ≤ 5 * K / 2} := by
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
  · exact hD
  · rw [abs_of_pos L.property]
    exact hD.trans (by linarith only [hL])

/-- The actual common count support is inside the same physical region
used by the coarse count and pressure estimate. -/
theorem exchangeUpperCoarseNativeChartFamily_physicalChartUnion_subset_enlarged
    (L M : SideLength) {m : ℕ} (cells : Finset (Child m)) {K : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) :
    (exchangeUpperCoarseNativeChartFamily L M cells hK hL hM hSep).physicalChartUnion ⊆
      exchangeCoarseMeshEnlarged L cells K := by
  intro x hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨c.val, c.property, exchangeUpperPhysicalChart_subset_coarseMeshNeighborhood L c.val hL hc⟩

end
end BoseEinstein

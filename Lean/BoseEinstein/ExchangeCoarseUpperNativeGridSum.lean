import BoseEinstein.ExchangeCoarseUpperNativeGibbsGridReadout
import BoseEinstein.ExchangeFillingMixedGridMultiple

/-! Reindex native occupation grid tests as a sum of independent chart marginals. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

noncomputable section

/-- Exactly every selected parent and every local child occur in the refined mesh. -/
def exchangeCoarseRefinedCellEquiv {p n : ℕ} (hn : 0 < n) (cells : Finset (Child p)) :
    {i // i ∈ exchangeCoarseMeshRefinement hn cells} ≃ {c // c ∈ cells} × Child n where
  toFun i := (⟨shiftedMeshParent hn i.val, (Finset.mem_filter.mp i.property).2⟩, shiftedMeshChild hn i.val)
  invFun w := ⟨exchangeUpperRefinedChild w.1.val w.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  left_inv i := by
    apply Subtype.ext
    apply shiftedMesh_parent_child_injective hn
    exact Prod.ext (by simp) (by simp)
  right_inv w := Prod.ext (Subtype.ext (by simp)) (by simp)

/-- The outgoing grid observable in one actual occupation is the sum of its
local multiple-count tests on each live auxiliary torus. -/
theorem exchangeCoarseUpperNativeGridSum
    (L M : SideLength) {p n : ℕ} (hn : 0 < n) (cells : Finset (Child p))
    (q : Option ({c // c ∈ cells} × Bool) → ℕ)
    (x : ExchangeSectorPositions (outputTorus L M) q) :
    let S := exchangeCoarseMeshRefinement hn cells
    let parent (i : {i // i ∈ S}) : {c // c ∈ cells} := ⟨shiftedMeshParent hn i.val, (Finset.mem_filter.mp i.property).2⟩
    let d := torusMeshWidth L p
    let l := torusMeshWidth L (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    (∑ i : {i // i ∈ S}, (localMultipleCount
      (localTorusPositionLift M ⁻¹' localHalfOpenCube
        (localGridOrigin base l (localSubdivisionIndex n (shiftedMeshChild hn i.val))) l)
      (x (some (parent i, false))) : ℝ)) =
      ∑ c : {c // c ∈ cells}, exchangeGridMultipleCountTest ⟨q (some (c, false)), M⟩
        base l (localSubdivisionFinset n) (x (some (c, false))) := by
  intro S parent d l base
  let T (c : {c // c ∈ cells}) (j : Fin 3 → ℤ) : ℝ :=
    localMultipleCount (localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l j) l) (x (some (c, false)))
  let e := exchangeCoarseRefinedCellEquiv hn cells
  let g := fun w : {c // c ∈ cells} × Child n ↦ T w.1 (localSubdivisionIndex n w.2)
  change (∑ i, g (e i)) = _
  rw [e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  unfold exchangeGridMultipleCountTest
  rw [localSubdivisionFinset, Finset.sum_map]

end
end BoseEinstein

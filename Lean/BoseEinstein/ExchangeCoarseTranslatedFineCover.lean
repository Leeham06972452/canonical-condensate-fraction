import BoseEinstein.ExchangeCoarseTranslatedReadout
import BoseEinstein.SparseFieldTorusGrowthMesh

/-! Finite healing-grid covers of translated fine cells near separated centers. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh
open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh
open private sparseMeshSignedIndex sparseMeshSignedIndex_injective sparseMesh_centerDiff
  sparseMesh_abs_signedIndex_le from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

private theorem exchangeCoarseGrid_cell_subset_parent (L : SideLength) {m n : ℕ}
    (hn : 0 < n) (i : Child (m * n)) :
    torusMeshCell L i ⊆ torusMeshCell L (shiftedMeshParent hn i) := by
  simpa [halfShiftedTorusMeshCell, halfShiftedTorusParentCell, halfGridOffset] using
    halfShiftedTorusMeshCell_subset_parent L hn (fun _ ↦ false) i

private def exchangeCoarseWideOffsets (m A : ℕ) : Finset (Child m) :=
  Finset.univ.filter (fun i ↦ ∀ j : Fin 3, |sparseMeshSignedIndex (i j)| ≤ (A : ℤ))

private theorem card_exchangeCoarseWideOffsets_le (m A : ℕ) :
    (exchangeCoarseWideOffsets m A).card ≤ (2 * A + 1) ^ 3 := by
  let G := Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-(A : ℤ)) (A : ℤ))
  have h := Finset.card_le_card_of_injOn (s := exchangeCoarseWideOffsets m A) (t := G)
    (fun (i : Child m) j ↦ sparseMeshSignedIndex (i j))
    (fun _ hi ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (abs_le.mp ((Finset.mem_filter.mp hi).2 j)))
    (fun i _ k _ hik ↦ funext fun j ↦ sparseMeshSignedIndex_injective m (congrFun hik j))
  refine h.trans_eq ?_
  have hCard : (Finset.Icc (-(A : ℤ)) (A : ℤ)).card = 2 * A + 1 := by rw [Int.card_Icc]; omega
  simp only [G, Fintype.card_piFinset, hCard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 2200000 in
/-- A finite family of translated fine cells meeting fixed healing-scale
neighborhoods fits inside a uniformly bounded number of translated parent
cells. The cover includes one separate home for each reference center. -/
theorem exists_exchangeCoarse_refinement_cover_of_coordinate
    (L : SideLength) {m n : ℕ} [NeZero m] (hn : 0 < n)
    {K R : ℝ} (hK : 0 < K) (hWidth : K ≤ torusMeshWidth L m) (hR : 0 ≤ R)
    {I : Type*} [Fintype I] (reference : I → Torus L)
    (hSep : Pairwise fun i j ↦ 2 * torusMeshWidth L m < torusDistance L (reference i) (reference j))
    (z : Torus L) (fine : Finset (Child (m * n)))
    (hNear : ∀ i ∈ fine, ∃ r : I, ∃ x ∈ exchangeCoarseTranslatedRegion L z (torusMeshCell L i),
      ∀ d : Fin 3, dist (reference r d) (x d) ≤ R * K) :
    ∃ s : Finset (Child m),
      fine ⊆ exchangeCoarseMeshRefinement hn s ∧ Fintype.card I ≤ s.card ∧
      s.card ≤ (1 + (2 * ⌈R + 1⌉₊ + 1) ^ 3) * Fintype.card I := by
  let d := torusMeshWidth L m
  let A := ⌈R + 1⌉₊
  let offset := exchangeCoarseWideOffsets m A
  let home (r : I) := Classical.choose (exists_mem_torusMeshCell L (NeZero.pos m) (reference r - z))
  have hHome (r : I) : reference r - z ∈ torusMeshCell L (home r) :=
    Classical.choose_spec (exists_mem_torusMeshCell L (NeZero.pos m) (reference r - z))
  let homes := Finset.univ.image home
  let extended := Finset.univ.biUnion (fun r : I ↦ offset.image (home r + ·))
  let s := homes ∪ extended
  have hd : 0 < d := hK.trans_le hWidth
  have hHomeInj : Function.Injective home := by
    intro r r' hh
    by_contra hne
    have h₁ := sparseField_torusMeshCell_dist_center_le L (NeZero.pos m) (home r) (hHome r)
    have h₂ := sparseField_torusMeshCell_dist_center_le L (NeZero.pos m) (home r') (hHome r')
    have hTri := torusDistance_triangle L (reference r - z) (torusMeshCenter L (home r)) (reference r' - z)
    rw [torusDistance_comm L (reference r - z) (torusMeshCenter L (home r)), hh] at hTri
    rw [hh] at h₁
    have hShift : torusDistance L (reference r - z) (reference r' - z) =
        torusDistance L (reference r) (reference r') := by
      simpa only [sub_eq_add_neg] using sparseField_torusDistance_add_right L (reference r) (reference r') (-z)
    rw [hShift] at hTri
    linarith only [h₁, h₂, hTri, hSep hne]
  have hHomes : homes.card = Fintype.card I := by
    simp only [homes, Finset.card_image_of_injective _ hHomeInj, Finset.card_univ]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, x, hx, hNearx⟩ := hNear i hi
    let v := shiftedMeshParent hn i
    let o := v - home r
    have hAdd : home r + o = v := by dsimp only [o]; abel
    have hv : x - z ∈ torusMeshCell L v := exchangeCoarseGrid_cell_subset_parent L hn i hx
    have ho : o ∈ offset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      have h1 := coordinateDist_meshCenter_le_of_mem_cell L v hv j
      have h2 := coordinateDist_meshCenter_le_of_mem_cell L (home r) (hHome r) j
      have hNear' : dist ((x - z) j) ((reference r - z) j) ≤ R * K := by
        simpa only [Pi.sub_apply, dist_sub_right, dist_comm] using hNearx j
      have hAB := dist_triangle (torusMeshCenter L v j) ((x - z) j) (torusMeshCenter L (home r) j)
      have hBC := dist_triangle ((x - z) j) ((reference r - z) j) (torusMeshCenter L (home r) j)
      rw [dist_comm ((reference r - z) j)] at hBC
      have hDist : dist (torusMeshCenter L v j) (torusMeshCenter L (home r) j) ≤ (R + 1) * d := by
        nlinarith only [h1, h2, hNear', hAB, hBC, mul_le_mul_of_nonneg_left hWidth hR]
      have hSum : home r j + o j = v j := congrFun hAdd j
      have hEq := sparseMesh_centerDiff L (home r j) (o j)
      rw [hSum] at hEq
      rw [dist_eq_norm, show torusMeshCenter L v j - torusMeshCenter L (home r) j =
        ((d * (sparseMeshSignedIndex (o j) : ℝ) : ℝ) : AddCircle L.val) from hEq,
        (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by
          rw [abs_of_pos L.property]
          exact sparseMesh_abs_signedIndex_le L (NeZero.pos m) (o j)), abs_mul, abs_of_pos hd] at hDist
      have hBound : |(sparseMeshSignedIndex (o j) : ℝ)| ≤ (A : ℝ) := by
        have h := hDist.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (R + 1)) hd.le)
        apply (mul_le_mul_iff_of_pos_left hd).mp
        simpa only [mul_comm d] using h
      exact_mod_cast hBound
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨o, ho, hAdd⟩⟩
  · rw [← hHomes]
    exact Finset.card_le_card Finset.subset_union_left
  · have hExtended : extended.card ≤ (Fintype.card I) * (2 * A + 1) ^ 3 := by
      calc
        _ ≤ ∑ _r : I, (2 * A + 1) ^ 3 := Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (card_exchangeCoarseWideOffsets_le m A))
        _ = _ := by simp
    exact (Finset.card_union_le homes extended).trans
      ((add_le_add hHomes.le hExtended).trans_eq (by dsimp only [A]; ring))

end
end BoseEinstein

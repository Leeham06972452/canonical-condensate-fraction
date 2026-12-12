import BoseEinstein.ExchangeCoarsePhysicalMesh
import BoseEinstein.RouteEncounterColoring

/-! Uniform coloring for disjoint physical exchange charts. -/

namespace BoseEinstein

open Function MeasureTheory Set GoodSiteRouting
open scoped Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private sparseMeshSignedIndex sparseMeshSignedIndex_injective sparseMesh_centerDiff
  sparseMesh_abs_signedIndex_le from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

/-- The ambient image of the concentric side `24K` auxiliary box. -/
def exchangeCoarseAuxiliaryBox (L : SideLength) {m : ℕ} (i : Child m) (K : ℝ) : Set (Torus L) :=
  {x | ∀ j : Fin 3, dist (torusMeshCenter L i j) (x j) ≤ 12 * K}

private def exchangeCoarseAuxiliaryHomeCells {m : ℕ} [NeZero m] (i : Child m) : Finset (Child m) :=
  Finset.univ.filter (fun v ↦ ∀ j : Fin 3, |sparseMeshSignedIndex ((v - i) j)| ≤ 13)

private theorem exchangeCoarseAuxiliary_card_bound {m : ℕ} (s : Finset (Child m))
    (index : Child m → Child m) (hIndex : Function.Injective index) :
    (s.filter (fun v ↦ ∀ j : Fin 3, |sparseMeshSignedIndex (index v j)| ≤ 13)).card ≤ 27 ^ 3 := by
  let F := s.filter (fun v ↦ ∀ j : Fin 3, |sparseMeshSignedIndex (index v j)| ≤ 13)
  let a (v : F) (j : Fin 3) := sparseMeshSignedIndex (index v.val j) + 13
  have hA (v : F) (j : Fin 3) : 0 ≤ a v j ∧ a v j < 27 := by
    have h := abs_le.mp ((Finset.mem_filter.mp v.property).2 j)
    dsimp only [a]
    omega
  let g (v : F) : Child 27 := fun j ↦ ⟨(a v j).toNat, by have := hA v j; omega⟩
  have hInj : Function.Injective g := by
    intro v w h
    apply Subtype.ext
    apply hIndex
    funext j
    apply sparseMeshSignedIndex_injective m
    have he : (a v j).toNat = (a w j).toNat := congrArg Fin.val (congrFun h j)
    have hv := (hA v j).1
    have hw := (hA w j).1
    unfold a at he hv hw
    omega
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective g hInj

private theorem mem_exchangeCoarseAuxiliaryHomeCells_of_mem_box (L : SideLength) {m : ℕ} [NeZero m]
    {K : ℝ} (hKwidth : K ≤ torusMeshWidth L m) {i v : Child m} {x : Torus L}
    (hx : x ∈ exchangeCoarseAuxiliaryBox L i K) (hv : x ∈ torusMeshCell L v) :
    v ∈ exchangeCoarseAuxiliaryHomeCells i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
  let d := torusMeshWidth L m
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.mpr (NeZero.pos m))
  have hBound : dist (torusMeshCenter L v j) (torusMeshCenter L i j) ≤ 13 * d := by
    have hh := (dist_triangle (torusMeshCenter L v j) (x j) (torusMeshCenter L i j)).trans
      (add_le_add (coordinateDist_meshCenter_le_of_mem_cell L v hv j)
        (by simpa only [dist_comm] using hx j))
    linarith only [hh, hKwidth, hd]
  have hAdd : i + (v - i) = v := by abel
  have hSum : i j + (v - i) j = v j := congrFun hAdd j
  have hEq := sparseMesh_centerDiff L (i j) ((v - i) j)
  rw [hSum] at hEq
  rw [dist_eq_norm, show torusMeshCenter L v j - torusMeshCenter L i j =
    ((d * (sparseMeshSignedIndex ((v - i) j) : ℝ) : ℝ) : AddCircle L.val) from hEq,
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by
      rw [abs_of_pos L.property]
      exact sparseMesh_abs_signedIndex_le L (NeZero.pos m) ((v - i) j)), abs_mul, abs_of_pos hd] at hBound
  have hR : |(sparseMeshSignedIndex ((v - i) j) : ℝ)| ≤ 13 := by
    apply (mul_le_mul_iff_of_pos_left hd).mp
    simpa only [mul_comm 13 d] using hBound
  exact_mod_cast hR

/-- A bounded number of classes suffices to make the side-24K exchange
charts disjoint within each class on an arbitrary periodic healing mesh. -/
theorem exists_exchangeCoarseAuxiliaryColoring (L : SideLength) {m : ℕ} [NeZero m]
    (s : Finset (Child m)) {K : ℝ} (hKwidth : K ≤ torusMeshWidth L m) :
    ∃ color : Child m → Fin (27 ^ 3 * (27 ^ 3 - 1) + 1),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → color i = color j →
        Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K) := by
  let A := exchangeCoarseAuxiliaryHomeCells (m := m)
  have hCard (i : Child m) (_ : i ∈ s) : (A i).card ≤ 27 ^ 3 :=
    exchangeCoarseAuxiliary_card_bound Finset.univ (· - i) (fun _ _ h ↦ sub_left_inj.mp h)
  have hUse (v : Child m) : (s.filter (fun i ↦ v ∈ A i)).card ≤ 27 ^ 3 := by
    simpa only [A, exchangeCoarseAuxiliaryHomeCells, Finset.mem_filter, Finset.mem_univ, true_and] using
      exchangeCoarseAuxiliary_card_bound s (v - ·) (fun _ _ h ↦ sub_right_inj.mp h)
  obtain ⟨color, hColor⟩ := routeEncounter_exists_coloring s A hCard hUse
  refine ⟨color, fun i hi j hj hij hc ↦ Set.disjoint_left.mpr fun x hx hy ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_mem_torusMeshCell L (NeZero.pos m) x
  exact Finset.disjoint_left.mp (hColor i hi j hj hij hc)
    (mem_exchangeCoarseAuxiliaryHomeCells_of_mem_box L hKwidth hx hv)
    (mem_exchangeCoarseAuxiliaryHomeCells_of_mem_box L hKwidth hy hv)

/-- The physical multiple count across an arbitrary coarse family is the
sum of the counts for the disjoint auxiliary color classes. The excess
and enlarged count cost only the fixed total number of colors. -/
theorem exchangeCoarseMesh_multiple_le_of_separatedAuxiliaryBoxes
    (L : SideLength) {m n : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (μ : Measure (ι → Torus L)) [IsProbabilityMeasure μ] (hn : 0 < n)
    {u K E C : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (s : Finset (Child m))
    {Color : Type*} [Fintype Color] (color : Child m → Color)
    (hColor : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → color i = color j →
      Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) :
    let l := torusMeshWidth L (m * n)
    let M (a : Finset (Child m)) := ∑ i ∈ exchangeCoarseMeshRefinement hn a,
      ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ
    let N (a : Finset (Child m)) := ∫ X, (localNumber (exchangeCoarseMeshEnlarged L a K) X : ℝ) ∂μ
    (∀ a : Finset (Child m), a ⊆ s → a.Nonempty →
      (∀ i ∈ a, ∀ j ∈ a, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox L i K) (exchangeCoarseAuxiliaryBox L j K)) →
      (u / l ^ 3) * M a ≤ C * (E + (a.card : ℝ) * K / l + u * N a)) →
    (u / l ^ 3) * M s ≤ (Fintype.card Color : ℝ) * C *
      (E + (s.card : ℝ) * K / l + u * N s) := by
  intro l M N hSeparated
  let S (c : Color) := s.filter (fun i ↦ color i = c)
  have hl : 0 < l := div_pos L.property (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos m) hn))
  have hN (a : Finset (Child m)) : 0 ≤ N a := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hPieces : (∑ c : Color, M (S c)) = M s := by
    let H (i : Child (m * n)) := ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ
    have hFilter (c : Color) :
        (exchangeCoarseMeshRefinement hn s).filter (fun i ↦ color (shiftedMeshParent hn i) = c) =
          exchangeCoarseMeshRefinement hn (S c) := by
      ext i
      simp only [exchangeCoarseMeshRefinement, S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hSum := Finset.sum_fiberwise (exchangeCoarseMeshRefinement hn s)
      (fun i ↦ color (shiftedMeshParent hn i)) H
    simp_rw [hFilter] at hSum
    exact hSum
  have hPiece (c : Color) : (u / l ^ 3) * M (S c) ≤ C * (E + (s.card : ℝ) * K / l + u * N s) := by
    by_cases hc : (S c).Nonempty
    swap
    · have hEmpty : M (S c) = 0 := by simp [M, Finset.not_nonempty_iff_eq_empty.mp hc, exchangeCoarseMeshRefinement]
      rw [hEmpty, mul_zero]
      positivity
    have hSub : S c ⊆ s := Finset.filter_subset _ _
    have hDom : exchangeCoarseMeshEnlarged L (S c) K ⊆ exchangeCoarseMeshEnlarged L s K := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, hSub hi, hxi⟩
    have hCount : N (S c) ≤ N s := by
      simpa only [mul_one] using exchange_integral_localNumber_mono
        (measurableSet_exchangeCoarseMeshEnlarged L (S c) K)
        (measurableSet_exchangeCoarseMeshEnlarged L s K) hDom
        (integrable_const (μ := μ) (1 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    refine (hSeparated (S c) hSub hc (fun i hi j hj hij ↦ hColor i (hSub hi) j (hSub hj) hij
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))).trans ?_
    have hCard : ((S c).card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
    gcongr
  rw [← hPieces, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun c _ ↦ hPiece c)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

end
end BoseEinstein

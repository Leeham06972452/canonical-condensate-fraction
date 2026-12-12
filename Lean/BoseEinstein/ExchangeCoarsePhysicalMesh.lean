import BoseEinstein.CanonicalExchangeOccupancyBootstrap
import BoseEinstein.CanonicalCloseProbeRegions
import BoseEinstein.SparseFieldTorusSmoothingMesh
import BoseEinstein.SparseProbeGeometry

/-! Periodic grid geometry and the physical coarse upper count. -/

namespace BoseEinstein

open Filter Function MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh
open private sparseMeshSignedIndex sparseMeshSignedIndex_injective sparseMesh_centerDiff
  sparseMesh_abs_signedIndex_le from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

/-- The union of the indicated cells of the actual periodic mesh. -/
def exchangeCoarseMeshRegion (L : SideLength) {m : ℕ} (s : Finset (Child m)) : Set (Torus L) :=
  ⋃ i ∈ s, torusMeshCell L i

theorem measurableSet_exchangeCoarseMeshRegion (L : SideLength) {m : ℕ} (s : Finset (Child m)) :
    MeasurableSet (exchangeCoarseMeshRegion L s) :=
  MeasurableSet.biUnion s.countable_toSet fun i _ ↦ measurableSet_torusMeshCell L i

/-- The concentric side `5K` enlargement of every selected cell, including
those crossing the seam of the physical torus. -/
def exchangeCoarseMeshEnlarged (L : SideLength) {m : ℕ} (s : Finset (Child m)) (K : ℝ) : Set (Torus L) :=
  ⋃ i ∈ s, {x | ∀ j : Fin 3, dist (torusMeshCenter L i j) (x j) ≤ 5 * K / 2}

theorem measurableSet_exchangeCoarseMeshEnlarged (L : SideLength) {m : ℕ}
    (s : Finset (Child m)) (K : ℝ) : MeasurableSet (exchangeCoarseMeshEnlarged L s K) := by
  refine MeasurableSet.biUnion s.countable_toSet fun i _ ↦ ?_
  have hSet : {x : Torus L | ∀ j : Fin 3, dist (torusMeshCenter L i j) (x j) ≤ 5 * K / 2} =
      ⋂ j : Fin 3, {x : Torus L | dist (torusMeshCenter L i j) (x j) ≤ 5 * K / 2} := by
    ext x
    simp
  rw [hSet]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_const.dist (measurable_pi_apply j)) measurable_const

private def exchangeCoarseMeshOffsets (m : ℕ) : Finset (Child m) :=
  Finset.univ.filter (fun i ↦ ∀ j : Fin 3, |sparseMeshSignedIndex (i j)| ≤ 3)

private theorem card_exchangeCoarseMeshOffsets_le (m : ℕ) :
    (exchangeCoarseMeshOffsets m).card ≤ 343 := by
  let G := Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-3 : ℤ) 3)
  have hMap := Finset.card_le_card_of_injOn
    (s := exchangeCoarseMeshOffsets m) (t := G) (fun (i : Child m) j ↦ sparseMeshSignedIndex (i j))
    (fun _ hi ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (abs_le.mp ((Finset.mem_filter.mp hi).2 j)))
    (fun i _ i' _ h ↦ funext fun j ↦ sparseMeshSignedIndex_injective m (congrFun h j))
  exact hMap.trans_eq (by simp [G, Fintype.card_piFinset, Int.card_Icc])

/-- The selected mesh cells and all their concentric enlargements have a
cover by at most `344` times as many cells of the original mesh. -/
theorem exists_exchangeCoarseMesh_cover (L : SideLength) {m : ℕ} [NeZero m]
    (s : Finset (Child m)) {K : ℝ} (hKwidth : K ≤ torusMeshWidth L m) :
    ∃ cover : Finset (Child m), s ⊆ cover ∧ cover.card ≤ 344 * s.card ∧
      exchangeCoarseMeshEnlarged L s K ⊆ exchangeCoarseMeshRegion L cover := by
  let offsets := exchangeCoarseMeshOffsets m
  let aux := s.biUnion (fun i ↦ offsets.image (i + ·))
  refine ⟨s ∪ aux, Finset.subset_union_left, ?_, ?_⟩
  · have hCard : aux.card ≤ ∑ _i ∈ s, 343 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦
        Finset.card_image_le.trans (card_exchangeCoarseMeshOffsets_le m))
    refine (Finset.card_union_le s aux).trans ((add_le_add le_rfl hCard).trans_eq ?_)
    simp only [Finset.sum_const, Nat.nsmul_eq_mul]
    ring
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨v, hxv⟩ := exists_mem_torusMeshCell L (NeZero.pos m) x
    let o := v - i
    have hAdd : i + o = v := by dsimp only [o]; abel
    have ho : o ∈ offsets := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      let d := torusMeshWidth L m
      have hd : 0 < d := div_pos L.property (Nat.cast_pos.mpr (NeZero.pos m))
      have hBound : dist (torusMeshCenter L v j) (torusMeshCenter L i j) ≤ 3 * d := by
        have hh := (dist_triangle (torusMeshCenter L v j) (x j) (torusMeshCenter L i j)).trans
          (add_le_add (coordinateDist_meshCenter_le_of_mem_cell L v hxv j)
            (by simpa only [dist_comm] using hxi j))
        linarith only [hh, hKwidth]
      have hSum : i j + o j = v j := congrFun hAdd j
      have hEq := sparseMesh_centerDiff L (i j) (o j)
      rw [hSum] at hEq
      rw [dist_eq_norm, show torusMeshCenter L v j - torusMeshCenter L i j =
        ((d * (sparseMeshSignedIndex (o j) : ℝ) : ℝ) : AddCircle L.val) from hEq,
        (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by
          rw [abs_of_pos L.property]
          exact sparseMesh_abs_signedIndex_le L (NeZero.pos m) (o j)), abs_mul, abs_of_pos hd] at hBound
      have hR : |(sparseMeshSignedIndex (o j) : ℝ)| ≤ 3 := by
        apply (mul_le_mul_iff_of_pos_left hd).mp
        simpa only [mul_comm 3 d] using hBound
      exact_mod_cast hR
    refine mem_iUnion₂.mpr ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨o, ho, hAdd⟩⟩), hxv⟩

/-- The fine cells whose parent lies in the selected coarse family. -/
def exchangeCoarseMeshRefinement {m n : ℕ} (hn : 0 < n) (s : Finset (Child m)) : Finset (Child (m * n)) :=
  Finset.univ.filter (fun i ↦ shiftedMeshParent hn i ∈ s)

theorem card_exchangeCoarseMeshRefinement_le {m n : ℕ} (hn : 0 < n) (s : Finset (Child m)) :
    (exchangeCoarseMeshRefinement hn s).card ≤ s.card * n ^ 3 := by
  have hCard := Finset.card_le_card_of_injOn
    (s := exchangeCoarseMeshRefinement hn s) (t := s ×ˢ (Finset.univ : Finset (Child n)))
    (fun i ↦ (shiftedMeshParent hn i, shiftedMeshChild hn i))
    (fun _ hi ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩)
    (shiftedMesh_parent_child_injective hn).injOn
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hCard

theorem exchangeCoarseMeshRefinement_region (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Finset (Child m)) :
    exchangeCoarseMeshRegion L (exchangeCoarseMeshRefinement hn s) = exchangeCoarseMeshRegion L s := by
  have hsub (i : Child (m * n)) : torusMeshCell L i ⊆ torusMeshCell L (shiftedMeshParent hn i) := by
    simpa [halfShiftedTorusMeshCell, halfShiftedTorusParentCell, halfGridOffset] using
      (halfShiftedTorusMeshCell_subset_parent L hn (fun _ ↦ false) i)
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨shiftedMeshParent hn i, (Finset.mem_filter.mp hi).2, hsub i hxi⟩
  · intro hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hxi⟩ := exists_mem_torusMeshCell L (Nat.mul_pos hm hn) x
    have he : shiftedMeshParent hn i = p := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell L hm hne) (hsub i hxi) hxp
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hp⟩, hxi⟩

/-- The fine width is chosen once per mesh by rounding the ratio of the
physical coarse width to the target fine side. -/
def exchangeCoarseMeshSubdivision (L : SideLength) (m : ℕ) (l₀ : ℝ) : ℕ :=
  ⌈torusMeshWidth L m / l₀⌉₊

theorem exchangeCoarseMeshSubdivision_width (L : SideLength) {m : ℕ}
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hWidth : l₀ ≤ torusMeshWidth L m) :
    let n := exchangeCoarseMeshSubdivision L m l₀
    let l := torusMeshWidth L (m * n)
    0 < n ∧ l₀ / 2 ≤ l ∧ l ≤ l₀ ∧ l * n = torusMeshWidth L m := by
  intro n l
  let d := torusMeshWidth L m
  have hd : 0 < d := hl₀.trans_le hWidth
  have hRatio : 1 ≤ d / l₀ := (one_le_div hl₀).mpr hWidth
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hd hl₀)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnLo : d / l₀ ≤ (n : ℝ) := Nat.le_ceil _
  have hnHi : (n : ℝ) ≤ 2 * (d / l₀) := by
    have h := Nat.ceil_lt_add_one (div_pos hd hl₀).le
    change (n : ℝ) < d / l₀ + 1 at h
    linarith only [h, hRatio]
  have hEq : l * (n : ℝ) = d := by
    unfold l d torusMeshWidth
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ hn₀.ne']
  refine ⟨hn, ?_, ?_, hEq⟩
  · apply (mul_le_mul_iff_of_pos_right hn₀).mp
    rw [hEq]
    have h := mul_le_mul_of_nonneg_right hnHi (show 0 ≤ l₀ / 2 by positivity)
    refine (mul_comm _ _).le.trans (h.trans_eq ?_)
    field_simp [hl₀.ne']
  · apply (mul_le_mul_iff_of_pos_right hn₀).mp
    rw [hEq, mul_comm]
    exact (div_le_iff₀ hl₀).mp hnLo

/-- On the actual periodic healing mesh, the physical multiple-occupancy
input at one uniformly rounded fine width implies the coarse union bound. -/
theorem exists_exchangeCoarseMesh_integral_localNumber_le {C : ℝ} (hC : 0 ≤ C) :
    ∃ l₀ D : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D ∧
    ∀ (L : SideLength) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
      (μ : Measure (ι → Torus L)) [IsProbabilityMeasure μ] {u K E : ℝ},
      0 < u → 1 ≤ K → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K → u * K ^ 3 = K → 0 ≤ E →
      let n := exchangeCoarseMeshSubdivision L m l₀
      let l := torusMeshWidth L (m * n)
      (∀ (hn : 0 < n) (s : Finset (Child m)), s.Nonempty →
        (u / l ^ 3) * (∑ i ∈ exchangeCoarseMeshRefinement hn s,
          ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ) ≤
          C * (E + (s.card : ℝ) * K / l + u * ∫ X, (localNumber (exchangeCoarseMeshEnlarged L s K) X : ℝ) ∂μ)) →
      ∀ s : Finset (Child m), (∫ X, (localNumber (exchangeCoarseMeshRegion L s) X : ℝ) ∂μ) ≤
        D * ((s.card : ℝ) * torusMeshWidth L m ^ 3 + E / u) := by
  obtain ⟨l₀, hl₀, hl₁, hSmall⟩ := exists_exchange_bootstrap_mesh hC (by norm_num : (0 : ℝ) ≤ 344)
  let D := 2 * (8 / (l₀ / 2) ^ 3 + C * l₀ ^ 2 + C * l₀ ^ 3)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨l₀, D, hl₀, hl₁, hD, ?_⟩
  intro L m _ ι _ μ _ u K E hu hK₁ hWidth hWidth' hScale hE n l hExchange s
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hm : 0 < m := NeZero.pos m
  obtain ⟨hn, hlo, hhi, hMul⟩ := exchangeCoarseMeshSubdivision_width L hl₀
    (hl₁.le.trans (hK₁.trans hWidth))
  change 0 < n at hn
  change l₀ / 2 ≤ l at hlo
  change l ≤ l₀ at hhi
  change l * (n : ℝ) = torusMeshWidth L m at hMul
  have hl : 0 < l := (half_pos hl₀).trans_le hlo
  have hSmall' : C * l ^ 3 * 344 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hhi 3) hC)
      (by norm_num)).trans hSmall
  by_cases hs : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa [exchangeCoarseMeshRegion, localNumber, localCellLabels] using (mul_nonneg hD (div_nonneg hE hu.le))
  let S := {a : Finset (Child m) // a.Nonempty}
  choose cover hcover using fun a : S ↦ exists_exchangeCoarseMesh_cover L a.val hWidth
  let next (a : S) : S := ⟨cover a, a.property.mono (hcover a).1⟩
  let J (a : S) := ↥(exchangeCoarseMeshRefinement hn a.val)
  let fine (a : S) (i : J a) := torusMeshCell L i.val
  have hFineCard (a : S) : (Fintype.card (J a) : ℝ) ≤ 8 * ((a.val.card : ℝ) * K ^ 3) / l ^ 3 := by
    have hnCap : (n : ℝ) ≤ 2 * K / l := by
      apply (le_div_iff₀ hl).mpr
      rw [mul_comm, hMul]
      exact hWidth'
    have hCard := (show (Fintype.card (J a) : ℝ) ≤ (a.val.card : ℝ) * (n : ℝ) ^ 3 by
      rw [Fintype.card_coe]
      exact_mod_cast card_exchangeCoarseMeshRefinement_le hn a.val)
    refine hCard.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnCap 3)
      (Nat.cast_nonneg _)).trans_eq ?_)
    rw [div_pow, mul_pow]
    ring
  have hRefine (a : S) : (⋃ i : J a, fine a i) = exchangeCoarseMeshRegion L a.val := by
    rw [← exchangeCoarseMeshRefinement_region L hm hn a.val]
    exact iUnion_subtype _ (fine a)
  have hCoarse := exchange_integral_coarse_count_of_multiple
    (integrable_const (μ := μ) (1 : ℝ)) (Eventually.of_forall fun _ ↦ zero_le_one)
    (by simp) (fun a : S ↦ a.val.card) (fun a ↦ exchangeCoarseMeshRegion L a.val)
    (fun a ↦ exchangeCoarseMeshEnlarged L a.val K) next J fine
    hu hK hScale hE hl (by norm_num : (0 : ℝ) ≤ 8) hC (by norm_num : (1 : ℝ) ≤ 344) hSmall'
    (fun a ↦ Finset.card_pos.mpr a.property) (fun a ↦ measurableSet_exchangeCoarseMeshRegion L a.val)
    (fun a ↦ measurableSet_exchangeCoarseMeshEnlarged L a.val K)
    (fun a ↦ by exact_mod_cast (hcover a).2.1) (fun a ↦ (hcover a).2.2)
    (fun a i ↦ measurableSet_torusMeshCell L (i : Child (m * n)))
    (fun a _ _ hne ↦ pairwise_disjoint_torusMeshCell L (Nat.mul_pos hm hn)
      (fun h ↦ hne (Subtype.ext h))) hRefine hFineCard (by
      intro a
      simp only [mul_one]
      change u / l ^ 3 * (∑ x : ↥(exchangeCoarseMeshRefinement hn a.val), ∫ X,
        (localMultipleCount (torusMeshCell L x.val) X : ℝ) ∂μ) ≤ _
      rw [Finset.univ_eq_attach, Finset.sum_attach (exchangeCoarseMeshRefinement hn a.val)
        (fun i ↦ ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ)]
      exact hExchange hn a.val a.property) (⟨s, hs⟩ : S)
  have hCoeff : 2 * (8 / l ^ 3 + C * l ^ 2 + C * l ^ 3) ≤ D := by
    unfold D
    gcongr
  simp only [mul_one] at hCoarse
  refine hCoarse.trans ((mul_le_mul_of_nonneg_right hCoeff (by positivity)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hD
  gcongr

end
end BoseEinstein

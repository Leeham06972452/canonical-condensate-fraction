import BoseEinstein.TorusShellVolume

/-!
# Uniform meshes of small torus cells

The half-open coordinate chart partitions the torus into measurable
cells of equal volume. A width proportional to the hard-core radius
keeps their diameters small and their volumes bounded below.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- The coordinate side length of an equally spaced torus mesh. -/
def torusMeshWidth (L : SideLength) (m : ℕ) : ℝ :=
  L.val / (m : ℝ)

private def meshCoordinate (L : SideLength) (x : AddCircle L.val) : ℝ :=
  ((AddCircle.equivIoc L.val 0) x).val

private theorem meshCoordinate_mem (L : SideLength) (x : AddCircle L.val) :
    meshCoordinate L x ∈ Ioc 0 L.val := by
  have h := ((AddCircle.equivIoc L.val 0) x).property
  simpa only [meshCoordinate, zero_add] using h

private theorem meshCoordinate_projects (L : SideLength) (x : AddCircle L.val) :
    (meshCoordinate L x : AddCircle L.val) = x :=
  (AddCircle.equivIoc L.val 0).symm_apply_apply x

private theorem measurePreserving_meshCoordinate (L : SideLength) :
    MeasurePreserving (meshCoordinate L) (volume : Measure (AddCircle L.val))
      ((volume : Measure ℝ).restrict (Ioc 0 L.val)) := by
  have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + L.val))).comp
      (AddCircle.measurePreserving_equivIoc L.val (a := 0))
  refine ⟨h.measurable, ?_⟩
  change Measure.map (Subtype.val ∘ AddCircle.equivIoc L.val 0) _ = _
  rw [h.map_eq, zero_add]

private def torusMeshInterval (L : SideLength) {m : ℕ} (i : Fin m) : Set (AddCircle L.val) :=
  meshCoordinate L ⁻¹' Ioc (torusMeshWidth L m * i.val) (torusMeshWidth L m * (i.val + 1 : ℕ))

/-- The open-left, closed-right mesh cell indexed by its three coordinates. -/
def torusMeshCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) : Set (Torus L) :=
  univ.pi (fun j ↦ torusMeshInterval L (i j))

theorem measurableSet_torusMeshCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) :
    MeasurableSet (torusMeshCell L i) :=
  MeasurableSet.pi (to_countable _) (fun _ _ ↦ (measurePreserving_meshCoordinate L).measurable measurableSet_Ioc)

private theorem torusMeshWidth_pos (L : SideLength) {m : ℕ} (hm : 0 < m) : 0 < torusMeshWidth L m :=
  div_pos L.property (Nat.cast_pos.mpr hm)

private theorem torusMeshWidth_mul (L : SideLength) {m : ℕ} (hm : 0 < m) :
    torusMeshWidth L m * (m : ℝ) = L.val :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'

private theorem volume_torusMeshInterval (L : SideLength) {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (volume : Measure (AddCircle L.val)) (torusMeshInterval L i) = ENNReal.ofReal (torusMeshWidth L m) := by
  let d := torusMeshWidth L m
  let J : Set ℝ := Ioc (d * i.val) (d * (i.val + 1 : ℕ))
  have hd := torusMeshWidth_pos L hm
  have hSub : J ⊆ Ioc 0 L.val := by
    apply Ioc_subset_Ioc (mul_nonneg hd.le (Nat.cast_nonneg _))
    rw [← torusMeshWidth_mul L hm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt) hd.le
  let h := measurePreserving_meshCoordinate L
  change (volume : Measure (AddCircle L.val)) (meshCoordinate L ⁻¹' J) = _
  rw [← Measure.map_apply h.measurable measurableSet_Ioc, h.map_eq,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hSub]
  change (volume : Measure ℝ) (Ioc (d * i.val) (d * (i.val + 1 : ℕ))) = _
  rw [Real.volume_Ioc, Nat.cast_add, Nat.cast_one]
  congr 1
  dsimp only [d]
  ring

/-- Every three-dimensional mesh cell has the same volume. -/
theorem volume_torusMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m) (i : Fin 3 → Fin m) :
    (volume : Measure (Torus L)) (torusMeshCell L i) = ENNReal.ofReal (torusMeshWidth L m ^ 3) := by
  change (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))))
    (univ.pi fun j ↦ torusMeshInterval L (i j)) = _
  rw [Measure.pi_pi]
  simp_rw [volume_torusMeshInterval L hm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (torusMeshWidth_pos L hm).le]

private theorem torusMeshInterval_cover (L : SideLength) {m : ℕ} (hm : 0 < m) (x : AddCircle L.val) :
    ∃ i : Fin m, x ∈ torusMeshInterval L i := by
  let d := torusMeshWidth L m
  let y := meshCoordinate L x
  let k := Nat.ceil (y / d)
  have hy : y ∈ Ioc 0 L.val := meshCoordinate_mem L x
  have hd : 0 < d := torusMeshWidth_pos L hm
  have hs : 0 < y / d := div_pos hy.1 hd
  have hk₀ : 0 < k := Nat.ceil_pos.mpr hs
  have hk : k ≤ m := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm (m : ℝ) d, show d * (m : ℝ) = L.val from torusMeshWidth_mul L hm]
    exact hy.2
  let i : Fin m := ⟨k - 1, by omega⟩
  have hUpper : y / d ≤ (k : ℝ) := Nat.le_ceil _
  have hLower : ((k - 1 : ℕ) : ℝ) < y / d := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk₀), Nat.cast_one]
    have hk' : (k : ℝ) < y / d + 1 := Nat.ceil_lt_add_one hs.le
    linarith
  refine ⟨i, ?_⟩
  change d * (k - 1 : ℕ) < y ∧ y ≤ d * (k - 1 + 1 : ℕ)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hk₀)]
  exact ⟨by simpa only [mul_comm] using (lt_div_iff₀ hd).mp hLower,
    by simpa only [mul_comm] using (div_le_iff₀ hd).mp hUpper⟩

/-- The finite mesh covers the torus, including its seam. -/
theorem exists_mem_torusMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m) (x : Torus L) :
    ∃ i : Fin 3 → Fin m, x ∈ torusMeshCell L i := by
  choose i hi using fun j : Fin 3 ↦ torusMeshInterval_cover L hm (x j)
  exact ⟨i, mem_univ_pi.mpr hi⟩

/-- Different mesh indices give disjoint cells. -/
theorem pairwise_disjoint_torusMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m) :
    Pairwise (Disjoint on (torusMeshCell L : (Fin 3 → Fin m) → Set (Torus L))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hd := torusMeshWidth_pos L hm
  apply hij
  funext k
  have hI := mem_univ_pi.mp hi k
  have hJ := mem_univ_pi.mp hj k
  change torusMeshWidth L m * ((i k).val : ℝ) < meshCoordinate L (x k) ∧
    meshCoordinate L (x k) ≤ torusMeshWidth L m * ((i k).val + 1 : ℕ) at hI
  change torusMeshWidth L m * ((j k).val : ℝ) < meshCoordinate L (x k) ∧
    meshCoordinate L (x k) ≤ torusMeshWidth L m * ((j k).val + 1 : ℕ) at hJ
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · have hSep := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hij) :
      (((i k).val + 1 : ℕ) : ℝ) ≤ (j k).val) hd.le
    exact (hJ.1.not_ge (hI.2.trans hSep))
  · have hSep := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hji) :
      (((j k).val + 1 : ℕ) : ℝ) ≤ (i k).val) hd.le
    exact (hI.1.not_ge (hJ.2.trans hSep))

private theorem norm_addCircle_coe_le_abs (L : SideLength) (r : ℝ) :
    ‖(r : AddCircle L.val)‖ ≤ |r| := by
  by_cases h : |r| ≤ L.val / 2
  · exact ((AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by simpa only [abs_of_pos L.property] using h)).le
  · exact ((AddCircle.norm_le_half_period L.val L.property.ne').trans
      (by simpa only [abs_of_pos L.property] using le_of_lt (lt_of_not_ge h)))

/-- The torus diameter of one mesh cell is at most three times its width. -/
theorem torusDistance_le_of_mem_torusMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {x y : Torus L} (hx : x ∈ torusMeshCell L i) (hy : y ∈ torusMeshCell L i) :
    torusDistance L x y ≤ 3 * torusMeshWidth L m := by
  let d := torusMeshWidth L m
  have hd : 0 ≤ d := (torusMeshWidth_pos L hm).le
  have hEach (k : Fin 3) : dist (x k) (y k) ≤ d := by
    let u := meshCoordinate L (x k)
    let v := meshCoordinate L (y k)
    have hX : u ∈ Ioc (d * (i k).val) (d * ((i k).val + 1 : ℕ)) := mem_univ_pi.mp hx k
    have hY : v ∈ Ioc (d * (i k).val) (d * ((i k).val + 1 : ℕ)) := mem_univ_pi.mp hy k
    have hWidth : d * ((i k).val + 1 : ℕ) = d * (i k).val + d := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hAbs : |u - v| ≤ d := by
      rw [hWidth] at hX hY
      exact abs_le.mpr ⟨by linarith [hX.1, hY.2], by linarith [hX.2, hY.1]⟩
    have hg : ((u - v : ℝ) : AddCircle L.val) = x k - y k := by
      rw [AddCircle.coe_sub, meshCoordinate_projects, meshCoordinate_projects]
    rw [dist_eq_norm, ← hg]
    exact (norm_addCircle_coe_le_abs L (u - v)).trans hAbs
  unfold torusDistance
  calc
    _ ≤ Real.sqrt (∑ _k : Fin 3, d ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum (fun k _ ↦ pow_le_pow_left₀ dist_nonneg (hEach k) 2))
    _ ≤ Real.sqrt ((3 * d) ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      nlinarith [sq_nonneg d]
    _ = _ := Real.sqrt_sq (mul_nonneg (by norm_num) hd)

/-- On sufficiently large tori, a mesh of cells of diameter below the core
radius has widths bounded below by a fixed fraction of that radius. -/
theorem exists_torusMeshWidth_between (L : SideLength) {a : ℝ} (ha : 0 < a) (hL : a / 4 ≤ L.val) :
    ∃ m : ℕ, 0 < m ∧ a / 8 ≤ torusMeshWidth L m ∧ torusMeshWidth L m ≤ a / 4 := by
  let d := a / 4
  let x := L.val / d
  let m := Nat.ceil x
  have hd : 0 < d := by dsimp only [d]; positivity
  have hx : 0 < x := div_pos L.property hd
  have hx₁ : 1 ≤ x := (le_div_iff₀ hd).2 (by simpa only [one_mul] using hL)
  have hm : 0 < m := Nat.ceil_pos.mpr hx
  have hmc : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht₁ : x ≤ (m : ℝ) := Nat.le_ceil x
  have ht₂ : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hLo : L.val ≤ (m : ℝ) * d := (div_le_iff₀ hd).1 ht₁
  have hHi : (m : ℝ) * d ≤ 2 * L.val := by
    have h := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 2 * x by linarith) hd.le
    change _ ≤ 2 * (L.val / d) * d at h
    rwa [mul_assoc, div_mul_cancel₀ _ hd.ne'] at h
  refine ⟨m, hm, (le_div_iff₀ hmc).mpr ?_, (div_le_iff₀ hmc).mpr ?_⟩
  · dsimp only [d] at hHi
    nlinarith [hHi]
  · simpa only [d, mul_comm] using hLo

private def torusTrimmedMeshInterval (L : SideLength) {m : ℕ} (i : Fin m) (w : ℝ) :
    Set (AddCircle L.val) :=
  meshCoordinate L ⁻¹' Ioc (torusMeshWidth L m * ((i.val : ℝ) + w))
    (torusMeshWidth L m * ((i.val : ℝ) + 1 - w))

/-- The part of the mesh cell left after trimming a fraction `w` of
its width from both sides in every coordinate. -/
def torusTrimmedMeshCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) (w : ℝ) : Set (Torus L) :=
  univ.pi (fun j ↦ torusTrimmedMeshInterval L (i j) w)

theorem measurableSet_torusTrimmedMeshCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) (w : ℝ) :
    MeasurableSet (torusTrimmedMeshCell L i w) :=
  MeasurableSet.pi (to_countable _) (fun _ _ ↦ (measurePreserving_meshCoordinate L).measurable measurableSet_Ioc)

theorem torusTrimmedMeshCell_subset (L : SideLength) {m : ℕ} (hm : 0 < m) (i : Fin 3 → Fin m)
    {w : ℝ} (hw : 0 ≤ w) : torusTrimmedMeshCell L i w ⊆ torusMeshCell L i := by
  intro X hX
  apply mem_univ_pi.mpr
  intro j
  have h := mem_univ_pi.mp hX j
  have hd : 0 ≤ torusMeshWidth L m := (torusMeshWidth_pos L hm).le
  apply Ioc_subset_Ioc _ _ h
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) hd
  · rw [Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hw) hd

theorem pairwise_disjoint_torusTrimmedMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 ≤ w) :
    Pairwise (Disjoint on (fun i : Fin 3 → Fin m ↦ torusTrimmedMeshCell L i w)) :=
  fun i j hij ↦ (pairwise_disjoint_torusMeshCell L hm hij).mono
    (torusTrimmedMeshCell_subset L hm i hw) (torusTrimmedMeshCell_subset L hm j hw)

private theorem volume_torusTrimmedMeshInterval (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin m) {w : ℝ} (hw : 0 ≤ w) :
    (volume : Measure (AddCircle L.val)) (torusTrimmedMeshInterval L i w) =
      ENNReal.ofReal (torusMeshWidth L m * (1 - 2 * w)) := by
  let d := torusMeshWidth L m
  let J : Set ℝ := Ioc (d * ((i.val : ℝ) + w)) (d * ((i.val : ℝ) + 1 - w))
  have hd := torusMeshWidth_pos L hm
  have hSub : J ⊆ Ioc 0 L.val := by
    apply Ioc_subset_Ioc (mul_nonneg hd.le (add_nonneg (Nat.cast_nonneg _) hw))
    rw [← torusMeshWidth_mul L hm]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hi := (Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt) : ((i.val + 1 : ℕ) : ℝ) ≤ (m : ℝ))
    rw [Nat.cast_add, Nat.cast_one] at hi
    linarith
  let h := measurePreserving_meshCoordinate L
  change (volume : Measure (AddCircle L.val)) (meshCoordinate L ⁻¹' J) = _
  rw [← Measure.map_apply h.measurable measurableSet_Ioc, h.map_eq,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hSub]
  change (volume : Measure ℝ) (Ioc (d * ((i.val : ℝ) + w)) (d * ((i.val : ℝ) + 1 - w))) = _
  rw [Real.volume_Ioc]
  congr 1
  change d * ((i.val : ℝ) + 1 - w) - d * ((i.val : ℝ) + w) = d * (1 - 2 * w)
  ring

/-- The trimmed mesh cell has the cube of the trimmed width as its
volume. -/
theorem volume_torusTrimmedMeshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) :
    (volume : Measure (Torus L)) (torusTrimmedMeshCell L i w) =
      ENNReal.ofReal ((torusMeshWidth L m * (1 - 2 * w)) ^ 3) := by
  change (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))))
    (univ.pi fun j ↦ torusTrimmedMeshInterval L (i j) w) = _
  rw [Measure.pi_pi]
  simp_rw [volume_torusTrimmedMeshInterval L hm (w := w) _ hw]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg (torusMeshWidth_pos L hm).le (by linarith))]

end
end BoseEinstein

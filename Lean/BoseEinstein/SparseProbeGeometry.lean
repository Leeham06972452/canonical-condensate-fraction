import BoseEinstein.CanonicalCloseShiftedChildMesh
import BoseEinstein.ConfinementGeometry
import BoseEinstein.VacancyMeshGeometry

/-! The physical coarse and fine cells in the two-anchor probe comparison. -/

namespace BoseEinstein

open Classical Function GoodSiteRouting MeasureTheory Set
open OAI.PeriodicCutoff

open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh
open private meshCoordinate meshCoordinate_projects from BoseEinstein.TorusUniformMesh

noncomputable section

private theorem meshWidth_pos (L : SideLength) {m : ℕ} (hm : 0 < m) :
    0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr hm)

private theorem coordinateDist_meshCenter_le_of_mem_trimmed (L : SideLength) {m : ℕ}
    (i : Child m) {w : ℝ} {x : Torus L}
    (hx : x ∈ torusTrimmedMeshCell L i w) (j : Fin 3) :
    dist (torusMeshCenter L i j) (x j) ≤ torusMeshWidth L m * (1 / 2 - w) := by
  let H := torusMeshWidth L m
  let a := H * ((i j).val + 1 / 2 : ℝ)
  let u := meshCoordinate L (x j)
  have hu := mem_univ_pi.mp hx j
  change u ∈ Ioc (H * ((i j).val + w)) (H * ((i j).val + 1 - w)) at hu
  have hAbs : |a - u| ≤ H * (1 / 2 - w) := by
    dsimp only [a]
    exact abs_le.mpr ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
  calc
    dist (torusMeshCenter L i j) (x j) = dist (a : AddCircle L.val) (u : AddCircle L.val) := by
      change dist (a : AddCircle L.val) (x j) = dist (a : AddCircle L.val) (meshCoordinate L (x j) : AddCircle L.val)
      rw [meshCoordinate_projects]
    _ ≤ |a - u| := circleDist_project_le L _ _
    _ ≤ _ := hAbs

private theorem torusDistance_le_of_coordinateDist_le (L : SideLength) (x y : Torus L)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, dist (x j) (y j) ≤ r) :
    torusDistance L x y ≤ Real.sqrt 3 * r := by
  unfold torusDistance
  calc
    _ ≤ Real.sqrt (∑ _j : Fin 3, r ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (h j) 2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hr]

/-- A centered core of side `λ * r` has covering radius `√3 * λ * r / 2`. -/
theorem torusDistance_meshCenter_le_of_mem_sparseProbeCore (L : SideLength) {m : ℕ}
    (hm : 0 < m) (i : Child m) {relativeSide : ℝ} (hSide : 0 ≤ relativeSide) {x : Torus L}
    (hx : x ∈ torusTrimmedMeshCell L i ((1 - relativeSide) / 2)) :
    torusDistance L (torusMeshCenter L i) x ≤ Real.sqrt 3 * (relativeSide * torusMeshWidth L m / 2) := by
  apply torusDistance_le_of_coordinateDist_le L _ _
    (div_nonneg (mul_nonneg hSide (meshWidth_pos L hm).le) (by norm_num))
  intro j
  have h := coordinateDist_meshCenter_le_of_mem_trimmed L i hx j
  convert h using 1
  ring

/-- Reducing the trim from `u` to `w` admits every torus displacement
shorter than the released margin, including across the periodic seam. -/
theorem mem_torusTrimmedMeshCell_of_distance_lt_trimGap (L : SideLength) {m : ℕ}
    (hm : 0 < m) (i : Child m) {u w : ℝ} (hw : 0 ≤ w) {x y : Torus L}
    (hx : x ∈ torusTrimmedMeshCell L i u)
    (hxy : torusDistance L x y < (u - w) * torusMeshWidth L m) :
    y ∈ torusTrimmedMeshCell L i w := by
  let r := torusMeshWidth L m
  have hr : 0 < r := meshWidth_pos L hm
  have hL : r * (m : ℝ) = L.val := div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  apply mem_univ_pi.mpr
  intro j
  obtain ⟨z, hz, _, hzNorm⟩ := centered_representative L.val (y j - x j)
  let a := meshCoordinate L (x j)
  have ha := mem_univ_pi.mp hx j
  change a ∈ Ioc (r * ((i j).val + u)) (r * ((i j).val + 1 - u)) at ha
  have hzDist : |z| = dist (x j) (y j) := by rw [← hzNorm, dist_comm, dist_eq_norm]
  have hzSmall : |z| < (u - w) * r := by
    rw [hzDist]
    exact (coordinateDist_le_torusDistance L x y j).trans_lt hxy
  have hInside : a + z ∈ Ioc (r * ((i j).val + w)) (r * ((i j).val + 1 - w)) :=
    ⟨by linarith only [ha.1, (abs_lt.mp hzSmall).1], by linarith only [ha.2, (abs_lt.mp hzSmall).2]⟩
  have hChart : a + z ∈ Ioc (0 : ℝ) (0 + L.val) := by
    have hIndex : ((i j).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
    refine Ioc_subset_Ioc (mul_nonneg hr.le (add_nonneg (Nat.cast_nonneg _) hw)) ?_ hInside
    rw [zero_add, ← hL]
    exact mul_le_mul_of_nonneg_left (by linarith only [hIndex, hw]) hr.le
  have hProject : ((a + z : ℝ) : AddCircle L.val) = y j := by
    rw [AddCircle.coe_add, meshCoordinate_projects, hz, add_sub_cancel]
  change meshCoordinate L (y j) ∈ Ioc (r * ((i j).val + w)) (r * ((i j).val + 1 - w))
  rw [← hProject]
  simpa only [meshCoordinate, AddCircle.equivIoc_coe_eq hChart] using hInside

/-- A displacement smaller than one eighth of a fine side cannot escape
the central half from the central quarter. -/
theorem mem_sparseProbeHalf_of_mem_quarter_of_distance_lt (L : SideLength) {m : ℕ}
    (hm : 0 < m) (i : Child m) {x y : Torus L} (hx : x ∈ torusTrimmedMeshCell L i (3 / 8))
    (hxy : torusDistance L x y < torusMeshWidth L m / 8) :
    y ∈ torusTrimmedMeshCell L i (1 / 4) :=
  mem_torusTrimmedMeshCell_of_distance_lt_trimGap L hm i (by norm_num) hx
    (by convert hxy using 1; ring)

/-- Leaving the union of half cores from a selected quarter core costs
at least one eighth of a fine side in torus distance. -/
theorem sparseProbeQuarterUnion_clearance (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) {x y : Torus L} (hx : x ∈ ⋃ i ∈ S, torusTrimmedMeshCell L i (3 / 8))
    (hy : y ∉ ⋃ i ∈ S, torusTrimmedMeshCell L i (1 / 4)) :
    torusMeshWidth L m / 8 ≤ torusDistance L x y := by
  by_contra! hxy
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ S, x ∈ torusTrimmedMeshCell L i (3 / 8) := by
    simpa only [mem_iUnion, exists_prop] using hx
  exact hy (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi,
    mem_sparseProbeHalf_of_mem_quarter_of_distance_lt L hm i hxi hxy⟩⟩)

/-- The triple coarse cube expressed using distances in the three circle
coordinates. This definition covers anchors across the periodic seam. -/
def sparseProbeGuard (L : SideLength) {m : ℕ} (i : Child m) : Set (Torus L) :=
  {a | ∀ j, dist (torusMeshCenter L i j) (a j) ≤ 3 * torusMeshWidth L m / 2}

theorem measurableSet_sparseProbeGuard (L : SideLength) {m : ℕ} (i : Child m) :
    MeasurableSet (sparseProbeGuard L i) := by
  have hSet : sparseProbeGuard L i =
      ⋂ j : Fin 3, {a | dist (torusMeshCenter L i j) (a j) ≤ 3 * torusMeshWidth L m / 2} := by
    ext x
    simp [sparseProbeGuard]
  rw [hSet]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_const.dist (measurable_pi_apply j)) measurable_const

private theorem coordinateDist_meshCenter_le_of_mem_cell (L : SideLength) {m : ℕ}
    (i : Child m) {x : Torus L} (hx : x ∈ torusMeshCell L i) (j : Fin 3) :
    dist (torusMeshCenter L i j) (x j) ≤ torusMeshWidth L m / 2 := by
  have hTrim : x ∈ torusTrimmedMeshCell L i 0 := by
    apply mem_univ_pi.mpr
    intro k
    have h := mem_univ_pi.mp hx k
    change meshCoordinate L (x k) ∈ Ioc (torusMeshWidth L m * (i k).val)
      (torusMeshWidth L m * (((i k).val + 1 : ℕ) : ℝ)) at h
    change meshCoordinate L (x k) ∈ Ioc (torusMeshWidth L m * ((i k).val + 0 : ℝ))
      (torusMeshWidth L m * ((i k).val + 1 - 0 : ℝ))
    simpa only [Nat.cast_add, Nat.cast_one, add_zero, sub_zero] using h
  convert coordinateDist_meshCenter_le_of_mem_trimmed L i hTrim j using 1
  ring

/-- Moving at most one coarse width from a root in the coarse cell places
an anchor in its triple cube. -/
theorem mem_sparseProbeGuard_of_dist_le (L : SideLength) {m : ℕ}
    (i : Child m) {x a : Torus L} (hx : x ∈ torusMeshCell L i)
    (hxa : torusDistance L x a ≤ torusMeshWidth L m) : a ∈ sparseProbeGuard L i := by
  intro j
  have h := (dist_triangle (torusMeshCenter L i j) (x j) (a j)).trans
    (add_le_add (coordinateDist_meshCenter_le_of_mem_cell L i hx j)
      ((coordinateDist_le_torusDistance L x a j).trans hxa))
  linarith only [h]

/-- An anchor in the triple cube is within four coarse widths of every
proposed root in the home cell. -/
theorem torusDistance_le_four_mul_of_mem_sparseProbeGuard (L : SideLength) {m : ℕ}
    (hm : 0 < m) (i : Child m) {x a : Torus L} (hx : x ∈ torusMeshCell L i)
    (ha : a ∈ sparseProbeGuard L i) : torusDistance L a x ≤ 4 * torusMeshWidth L m := by
  let H := torusMeshWidth L m
  have hH : 0 ≤ H := (meshWidth_pos L hm).le
  have hCoord (j : Fin 3) : dist (a j) (x j) ≤ 2 * H := by
    have ha' := ha j
    rw [dist_comm] at ha'
    have h := (dist_triangle (a j) (torusMeshCenter L i j) (x j)).trans
      (add_le_add ha' (coordinateDist_meshCenter_le_of_mem_cell L i hx j))
    linarith only [h]
  refine (torusDistance_le_of_coordinateDist_le L a x (mul_nonneg (by norm_num) hH) hCoord).trans ?_
  have hS : Real.sqrt 3 ≤ 2 := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
      (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2))
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    mul_le_mul_of_nonneg_right hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)

/-- Coarse separation in one periodic coordinate gives disjoint anchor guards. -/
theorem disjoint_sparseProbeGuard (L : SideLength) {m : ℕ} (i i' : Child m)
    (h : ∃ j : Fin 3, 3 * torusMeshWidth L m < dist (torusMeshCenter L i j) (torusMeshCenter L i' j)) :
    Disjoint (sparseProbeGuard L i) (sparseProbeGuard L i') := by
  obtain ⟨j, hj⟩ := h
  apply Set.disjoint_left.mpr
  intro a ha ha'
  have hOther := ha' j
  rw [dist_comm] at hOther
  have hUpper := (dist_triangle (torusMeshCenter L i j) (a j) (torusMeshCenter L i' j)).trans
    (add_le_add (ha j) hOther)
  linarith only [hj, hUpper]

/-- The concentric core of a fine cell stays in its home coarse cell. -/
theorem sparseProbeCore_subset_coarseCell (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i : Child (m * n)) {w : ℝ} (hw : 0 ≤ w) :
    torusTrimmedMeshCell L i w ⊆ torusMeshCell L (shiftedMeshParent hn i) := by
  refine (torusTrimmedMeshCell_subset L (Nat.mul_pos hm hn) i hw).trans ?_
  have h := halfShiftedTorusMeshCell_subset_parent L hn (fun _ ↦ false) i
  intro x hx
  have hChild : x ∈ halfShiftedTorusMeshCell L (fun _ ↦ false) i := by
    simpa [halfShiftedTorusMeshCell, halfGridOffset] using hx
  simpa [halfShiftedTorusParentCell, halfGridOffset] using h hChild

/-- The trace of the union on a coarse cell contains precisely the cores
whose home index is that coarse cell. -/
theorem sparseProbeCoreUnion_inter_coarseCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (S : Finset (Child (m * n))) (p : Child m)
    {w : ℝ} (hw : 0 ≤ w) :
    (⋃ i ∈ S, torusTrimmedMeshCell L i w) ∩ torusMeshCell L p =
      ⋃ i ∈ S.filter (fun i ↦ shiftedMeshParent hn i = p), torusTrimmedMeshCell L i w := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, exists_prop, Finset.mem_filter]
  constructor
  · rintro ⟨⟨i, hi, hx⟩, hp⟩
    have hParent := sparseProbeCore_subset_coarseCell L hm hn i hw hx
    have hEq : shiftedMeshParent hn i = p := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell L hm hne) hParent hp
    exact ⟨i, ⟨hi, hEq⟩, hx⟩
  · rintro ⟨i, ⟨hi, rfl⟩, hx⟩
    exact ⟨⟨i, hi, hx⟩, sparseProbeCore_subset_coarseCell L hm hn i hw hx⟩

/-- The short spatial signature records the old root's home and the two
anchor displacements. -/
def sparseProbeAnchorSignature (L : SideLength) {m : ℕ} (i : Child m) (R : ℝ) :
    Set (Torus L × (Fin 2 → Torus L)) :=
  {q | q.1 ∈ torusMeshCell L i ∧ ∀ d, torusDistance L q.1 (q.2 d) ≤ R}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem measurableSet_sparseProbeAnchorSignature (L : SideLength) {m : ℕ} (i : Child m) (R : ℝ) :
    MeasurableSet (sparseProbeAnchorSignature L i R) := by
  let A (d : Fin 2) : Set (Torus L × (Fin 2 → Torus L)) :=
    {q | torusDistance L q.1 (q.2 d) ≤ R}
  have hSet : sparseProbeAnchorSignature L i R = Prod.fst ⁻¹' torusMeshCell L i ∩ ⋂ d, A d := by
    ext q
    simp [sparseProbeAnchorSignature, A]
  have hA (d : Fin 2) : MeasurableSet (A d) := by
    let B : Set (Torus L × Torus L) := {q | torusDistance L q.1 q.2 ≤ R}
    have hB : MeasurableSet B := (isClosed_le (continuous_torusDistance L) continuous_const).measurableSet
    have hPair : Measurable (fun q : Torus L × (Fin 2 → Torus L) ↦ (q.1, q.2 d)) :=
      measurable_fst.prodMk ((measurable_pi_apply d).comp measurable_snd)
    exact hPair hB
  rw [hSet]
  exact (measurable_fst (measurableSet_torusMeshCell L i)).inter (MeasurableSet.iInter hA)

/-- Restrict any finite supply of candidates to the short spatial test. -/
def sparseProbePassingAnchors {I : Type*} (L : SideLength) {m : ℕ} (i : Child m) (R : ℝ)
    (S : Finset I) (root : I → Torus L) (anchor : I → Fin 2 → Torus L) : Finset I :=
  S.filter (fun j ↦ (root j, anchor j) ∈ sparseProbeAnchorSignature L i R)

theorem mem_sparseProbePassingAnchors_iff {I : Type*} (L : SideLength) {m : ℕ} (i : Child m) (R : ℝ)
    (S : Finset I) (root : I → Torus L) (anchor : I → Fin 2 → Torus L) (j : I) :
    j ∈ sparseProbePassingAnchors L i R S root anchor ↔
      j ∈ S ∧ root j ∈ torusMeshCell L i ∧ ∀ d, torusDistance L (root j) (anchor j d) ≤ R :=
  Finset.mem_filter

/-- An accepted pair lies in the guard and has the uniform replant
distance bound throughout every probe in the same coarse cell. -/
theorem sparseProbePassingAnchors_guard_and_near {I : Type*} (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (i : Child (m * n)) {R w : ℝ}
    (hR : R ≤ torusMeshWidth L m) (hw : 0 ≤ w) (S : Finset I)
    (root : I → Torus L) (anchor : I → Fin 2 → Torus L) {j : I}
    (hj : j ∈ sparseProbePassingAnchors L (shiftedMeshParent hn i) R S root anchor) :
    (∀ d, anchor j d ∈ sparseProbeGuard L (shiftedMeshParent hn i)) ∧
      ∀ x ∈ torusTrimmedMeshCell L i w, ∀ d, torusDistance L (anchor j d) x ≤ 4 * torusMeshWidth L m := by
  obtain ⟨_, hRoot, hAnchor⟩ := (mem_sparseProbePassingAnchors_iff L _ R S root anchor j).mp hj
  have hGuard (d : Fin 2) : anchor j d ∈ sparseProbeGuard L (shiftedMeshParent hn i) :=
    mem_sparseProbeGuard_of_dist_le L _ hRoot ((hAnchor d).trans hR)
  exact ⟨hGuard, fun x hx d ↦ torusDistance_le_four_mul_of_mem_sparseProbeGuard L hm _
    (sparseProbeCore_subset_coarseCell L hm hn i hw hx) (hGuard d)⟩

end
end BoseEinstein

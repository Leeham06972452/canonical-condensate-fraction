import BoseEinstein.SparseProbeWarmRelativeFineGeometry
import BoseEinstein.SparseProbeWarmRelativeOccupancyTransfer

/-! The actual relative anchor cells fit into a finite fine patch around
the separated native coarse centers. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped Classical

open private coordinateDist_meshCenter_le_of_mem_cell torusDistance_le_of_coordinateDist_le from BoseEinstein.SparseProbeGeometry

noncomputable section

/-- Euclidean torus separation of native coarse centers gives the
coordinate separation used by the disjoint relative unit chart lemma. -/
theorem sparseProbeWarm_relativeCoordinateSeparation {I : Type*} (L : SideLength) {H : ℝ} (hH : 1 ≤ H)
    (origin : I → Point) (hSep : Pairwise fun i j ↦ 30 * H ≤ torusDistance L
      (localTorusPositionProject L (origin i)) (localTorusPositionProject L (origin j))) :
    Pairwise fun i j ↦ ∃ l : Fin 3, 3 * H + 4 <
      dist (localTorusPositionProject L (origin i) l) (localTorusPositionProject L (origin j) l) := by
  intro i j hij
  by_contra! h
  have h' := torusDistance_le_of_coordinateDist_le L (localTorusPositionProject L (origin i))
    (localTorusPositionProject L (origin j)) (by linarith only [hH] : 0 ≤ 3 * H + 4) h
  have hs : Real.sqrt 3 ≤ 2 := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
      (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2))
  have hb := mul_le_mul_of_nonneg_right hs (by linarith only [hH] : 0 ≤ 3 * H + 4)
  have hSep' := hSep hij
  linarith only [h', hb, hSep', hH]

/-- The ordinary fine mesh cells meeting the relative anchor charts. -/
def sparseProbeWarmRelativeFinePatch {I : Type*} [Fintype I] (L : SideLength) (H : ℝ)
    (origin : I → Point) (fine : ℕ) : Finset (Child fine) :=
  Finset.univ.filter fun j ↦ ∃ i c, (sparseProbeRelativeAnchorCell L H (origin i) c ∩ torusMeshCell L j).Nonempty

theorem sparseProbeWarmRelativeFinePatch_cover {I : Type*} [Fintype I] (L : SideLength) (H : ℝ)
    (origin : I → Point) {fine : ℕ} (hf : 0 < fine) (i : I) (c : SparseProbeAnchorOffset H)
    {x : Torus L} (hx : x ∈ sparseProbeRelativeAnchorCell L H (origin i) c) :
    ∃ j ∈ sparseProbeWarmRelativeFinePatch L H origin fine, x ∈ torusMeshCell L j := by
  obtain ⟨j, hj⟩ := exists_mem_torusMeshCell L hf x
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, c, x, hx, hj⟩, hj⟩

/-- The ordinary fine mesh patch is contained in the coarse reference
cubes enlarged by a fixed multiple of the actual width. -/
theorem sparseProbeWarmRelativeFinePatch_coordinate_le {I : Type*} [Fintype I] (L : SideLength)
    {H : ℝ} (hH : 1 ≤ H) (origin : I → Point) {fine : ℕ} (hFine : torusMeshWidth L fine ≤ 1)
    {j : Child fine} (hj : j ∈ sparseProbeWarmRelativeFinePatch L H origin fine) :
    ∃ i, ∀ x ∈ torusMeshCell L j, ∀ d : Fin 3, dist (localTorusPositionProject L (origin i) d) (x d) ≤ 5 * H := by
  obtain ⟨i, c, y, hy, hy'⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨i, fun x hx d ↦ ?_⟩
  have ha := sparseProbeRelativeAnchorCell_coordinateDist_le L (by linarith only [hH]) (origin i) c hy d
  have h₁ := coordinateDist_meshCenter_le_of_mem_cell L j hy' d
  have h₂ := coordinateDist_meshCenter_le_of_mem_cell L j hx d
  rw [dist_comm] at h₁
  have hxy := (dist_triangle (y d) (torusMeshCenter L j d) (x d)).trans (add_le_add h₁ h₂)
  exact (dist_triangle _ (y d) _).trans (by linarith only [ha, hxy, hH, hFine])

end
end BoseEinstein

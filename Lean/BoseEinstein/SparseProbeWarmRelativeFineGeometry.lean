import BoseEinstein.SparseProbeWarmUnitAnchorCover
import BoseEinstein.SweptNeighborhood

/-! Each relative anchor unit cell meets uniformly many physical fine
cells, even if its local chart crosses the torus seam. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry
open private torus_volume_closedBall_le from BoseEinstein.SweptNeighborhood

noncomputable section

private theorem sparseProbeProjection_coord_dist_le (L : SideLength) (x y : Point) (j : Fin 3) :
    dist (localTorusPositionProject L x j) (localTorusPositionProject L y j) ≤ |x j - y j| := by
  change dist (x j : AddCircle L.val) (y j : AddCircle L.val) ≤ _
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- A relative unit cell fits in the physical radius-one-half cube about
its specified chart center. -/
theorem sparseProbeRelativeAnchorCell_subset_closedBall (L : SideLength) (H : ℝ) (origin : Point)
    (c : SparseProbeAnchorOffset H) : sparseProbeRelativeAnchorCell L H origin c ⊆
      Metric.closedBall (localTorusPositionProject L (sparseProbeAnchorOffsetCenter H origin c)) (1 / 2) := by
  intro x hx
  rw [Metric.mem_closedBall]
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro j
  rw [← sparseProbeCoarseLift_project L origin x]
  exact (sparseProbeProjection_coord_dist_le L _ _ j).trans
    (sparseProbeCoarseLift_dist_anchorOffsetCenter_le L H origin c hx j)

/-- A mesh whose fine width is at least `r₀` has a uniform upper bound on
the number of cells meeting any one relative unit cell. -/
theorem card_sparseProbeRelativeAnchorCell_inter_torusMeshCell_le (L : SideLength) {n : ℕ} (hn : 0 < n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hWidth : r₀ ≤ torusMeshWidth L n) (H : ℝ) (origin : Point)
    (c : SparseProbeAnchorOffset H) :
    ((Finset.univ.filter fun j : Fin 3 → Fin n ↦
      (sparseProbeRelativeAnchorCell L H origin c ∩ torusMeshCell L j).Nonempty).card : ℝ) ≤ (2 + r₀⁻¹) ^ 3 := by
  let r := torusMeshWidth L n
  let F := Finset.univ.filter fun j : Fin 3 → Fin n ↦
    (sparseProbeRelativeAnchorCell L H origin c ∩ torusMeshCell L j).Nonempty
  let center := localTorusPositionProject L (sparseProbeAnchorOffsetCenter H origin c)
  let D (j : F) := torusMeshCell L j.val
  have hr : 0 < r := hr₀.trans_le hWidth
  have hAll : (⋃ j, D j) ⊆ Metric.closedBall center (r + 1 / 2) := by
    intro x hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hy'⟩ := (Finset.mem_filter.mp j.property).2
    have hyC := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (Metric.mem_closedBall.mp (sparseProbeRelativeAnchorCell_subset_closedBall L H origin c hy))
    rw [Metric.mem_closedBall]
    apply (dist_pi_le_iff (by positivity : 0 ≤ r + 1 / 2)).mpr
    intro k
    have hxy : dist (x k) (y k) ≤ r := by
      have h₁ := coordinateDist_meshCenter_le_of_mem_cell L j.val hx k
      have h₂ := coordinateDist_meshCenter_le_of_mem_cell L j.val hy' k
      rw [dist_comm] at h₁
      exact (dist_triangle _ (torusMeshCenter L j.val k) _).trans (by linarith only [h₁, h₂])
    exact (dist_triangle _ (y k) _).trans (add_le_add hxy (hyC k))
  have hD (j : F) : MeasurableSet (D j) := measurableSet_torusMeshCell L j.val
  have hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := fun i j h ↦
    pairwise_disjoint_torusMeshCell L hn (fun hij ↦ h (Subtype.ext hij))
  have hVolume : (volume : Measure (Torus L)) (⋃ j, D j) = ENNReal.ofReal ((F.card : ℝ) * r ^ 3) := by
    rw [measure_iUnion hDisj hD, tsum_fintype, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hV (j : F) : (volume : Measure (Torus L)) (D j) = ENNReal.ofReal (r ^ 3) :=
      volume_torusMeshCell L hn j.val
    simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_natCast, nsmul_eq_mul]
  have hRaw := (measure_mono hAll).trans (torus_volume_closedBall_le L _ (by positivity) center)
  rw [hVolume] at hRaw
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hReal
  change (F.card : ℝ) ≤ (2 + r₀⁻¹) ^ 3
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  have hInv : 1 ≤ r₀⁻¹ * r := by rwa [← div_eq_inv_mul, one_le_div hr₀]
  calc
    _ ≤ (2 * (r + 1 / 2)) ^ 3 := hReal
    _ ≤ ((2 + r₀⁻¹) * r) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hInv]) _
    _ = _ := by rw [mul_pow]

end
end BoseEinstein

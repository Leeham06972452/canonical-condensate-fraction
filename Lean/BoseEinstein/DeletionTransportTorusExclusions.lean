import BoseEinstein.CuttingTilingGeometry
import BoseEinstein.GoodSiteRoutingNeighborhood
import BoseEinstein.HardSphereVacancyInsertion
import BoseEinstein.TorusUniformMesh

/-!
# Torus exclusion geometry for deletion transport

The excluded set has uniformly bounded volume. Anchors close enough for an
exclusion to be possible have neighboring mesh indices, including at the seam.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The points excluded by a fixed position at the mark cut. -/
def deletionTorusExclusionBall (L : SideLength) (z : Torus L) (s : ℝ) : Set (Torus L) :=
  {x | torusDistance L z x ≤ s}

theorem measurableSet_deletionTorusExclusionBall (L : SideLength) (z : Torus L) (s : ℝ) :
    MeasurableSet (deletionTorusExclusionBall L z s) :=
  measurableSet_le ((continuous_torusDistance L).comp (continuous_const.prodMk continuous_id)).measurable
    measurable_const

/-- The cubic exclusion-volume bound is independent of the torus size and center. -/
theorem volume_deletionTorusExclusionBall_le (L : SideLength) (z : Torus L) {s : ℝ}
    (hs : 0 ≤ s) :
    (volume : Measure (Torus L)).real (deletionTorusExclusionBall L z s) ≤ 4 * Real.pi * s ^ 3 := by
  have hSet : deletionTorusExclusionBall L z s =
      {x | 0 ≤ torusDistance L z x ∧ torusDistance L z x ≤ s} := by
    ext x
    exact ⟨fun hx ↦ ⟨Real.sqrt_nonneg _, hx⟩, And.right⟩
  have h := volume_torusShell_le L z (a := 0) (R := s) le_rfl hs
  rw [← hSet, sub_zero, show 4 * Real.pi * s ^ 2 * s = 4 * Real.pi * s ^ 3 by ring] at h
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * s ^ 3)] at hReal

private theorem coordinateNear_of_dist_lt_meshWidth (L : SideLength) {m : ℕ} (hm : 0 < m)
    (q : ℕ) (i j : Fin m) (x y : ℝ)
    (hx : x ∈ Ioc (torusMeshWidth L m * (i.val : ℝ))
      (torusMeshWidth L m * ((i.val : ℝ) + 1)))
    (hy : y ∈ Ioc (torusMeshWidth L m * (j.val : ℝ))
      (torusMeshWidth L m * ((j.val : ℝ) + 1)))
    (hDist : dist (x : AddCircle L.val) (y : AddCircle L.val) < (q : ℝ) * torusMeshWidth L m) :
    GoodSiteRouting.CoordinateNear q i j := by
  wlog hij : i.val ≤ j.val generalizing i j x y
  · exact (this j i y x hy hx (by simpa only [dist_comm] using hDist) (by omega)).symm
  by_contra hNear
  have hGap : q < j.val - i.val ∧ q < m - (j.val - i.val) := by
    simpa only [GoodSiteRouting.CoordinateNear, Nat.dist, Nat.sub_eq_zero_of_le hij, zero_add,
      not_or, not_le] using hNear
  let r := torusMeshWidth L m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr : 0 < r := div_pos L.property hm'
  have hrm : r * (m : ℝ) = L.val := div_mul_cancel₀ _ hm'.ne'
  have hg₁ : (i.val : ℝ) + (q : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + q + 1 ≤ j.val by omega)
  have hg₂ : (j.val : ℝ) + (q : ℝ) + 1 ≤ (m : ℝ) + (i.val : ℝ) := by
    exact_mod_cast (show j.val + q + 1 ≤ m + i.val by omega)
  have h₁ : (q : ℝ) * r ≤ y - x := by
    nlinarith only [mul_le_mul_of_nonneg_left hg₁ hr.le, hx.2, hy.1]
  have h₂ : y - x ≤ L.val - (q : ℝ) * r := by
    nlinarith only [mul_le_mul_of_nonneg_left hg₂ hr.le, hx.1, hy.2, hrm]
  exact hDist.not_ge (addCircle_dist_ge_of_gap L h₁ h₂)

/-- A physical distance smaller than `q` mesh widths implies that the cell
indices are within periodic lattice distance `q` in every coordinate. -/
theorem periodicNear_of_torusDistance_lt_meshWidth (L : SideLength) {m : ℕ} (hm : 0 < m)
    (q : ℕ) {i j : GoodSiteRouting.Child m} {x y : Torus L}
    (hx : x ∈ torusMeshCell L i) (hy : y ∈ torusMeshCell L j)
    (hDist : torusDistance L x y < (q : ℝ) * torusMeshWidth L m) :
    GoodSiteRouting.PeriodicNear q i j := by
  intro k
  let x' := ((AddCircle.equivIoc L.val 0) (x k)).val
  let y' := ((AddCircle.equivIoc L.val 0) (y k)).val
  have hx' := mem_univ_pi.mp hx k
  have hy' := mem_univ_pi.mp hy k
  change x' ∈ Ioc (torusMeshWidth L m * (i k).val) (torusMeshWidth L m * ((i k).val + 1 : ℕ)) at hx'
  change y' ∈ Ioc (torusMeshWidth L m * (j k).val) (torusMeshWidth L m * ((j k).val + 1 : ℕ)) at hy'
  have hxProj : (x' : AddCircle L.val) = x k :=
    (AddCircle.equivIoc L.val 0).symm_apply_apply (x k)
  have hyProj : (y' : AddCircle L.val) = y k :=
    (AddCircle.equivIoc L.val 0).symm_apply_apply (y k)
  have hCoord : dist (x k) (y k) ≤ torusDistance L x y := by
    have hSum := Finset.single_le_sum (f := fun l : Fin 3 ↦ dist (x l) (y l) ^ 2)
      (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
    simpa only [Real.sqrt_sq dist_nonneg, torusDistance] using Real.sqrt_le_sqrt hSum
  apply coordinateNear_of_dist_lt_meshWidth L hm q (i k) (j k) x' y'
  · simpa only [Nat.cast_add, Nat.cast_one] using hx'
  · simpa only [Nat.cast_add, Nat.cast_one] using hy'
  · simpa only [hxProj, hyProj] using hCoord.trans_lt hDist

/-- Retained marks can violate an exclusion only when their home sites
are in the periodic encounter neighborhood. -/
theorem periodicNear_of_deletionTorusExclusion (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : GoodSiteRouting.Child m} {a b x y : Torus L} {s : ℝ}
    (ha : a ∈ torusMeshCell L i) (hb : b ∈ torusMeshCell L j)
    (hx : torusDistance L a x ≤ 6 * torusMeshWidth L m)
    (hy : torusDistance L b y ≤ 6 * torusMeshWidth L m)
    (hs : s ≤ torusMeshWidth L m) (hExcluded : y ∈ deletionTorusExclusionBall L x s) :
    GoodSiteRouting.PeriodicNear 30 i j := by
  let r := torusMeshWidth L m
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hxy : torusDistance L a y ≤ 6 * r + s :=
    (torusDistance_triangle L a x y).trans (add_le_add hx hExcluded)
  have hy' : torusDistance L y b ≤ 6 * r := by rwa [torusDistance_comm L y b]
  have hab : torusDistance L a b ≤ 6 * r + s + 6 * r :=
    (torusDistance_triangle L a y b).trans (add_le_add hxy hy')
  apply periodicNear_of_torusDistance_lt_meshWidth L hm 30 ha hb
  change torusDistance L a b < 30 * r
  linarith only [hab, hs, hr]

end
end BoseEinstein

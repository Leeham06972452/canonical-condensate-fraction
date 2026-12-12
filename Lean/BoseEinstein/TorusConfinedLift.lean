import BoseEinstein.LocalPairClearance
import BoseEinstein.ConfinementGeometry
import OAI.Analysis.HardSphere.Operators.FreeTransition

/-!
# Exact lifts of torus paths confined to a local ball
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

private theorem abs_le_of_circle_norm_le (L : SideLength) {R : ℝ} (hR : R < L.val / 2)
    {f : Time → ℝ} (hf : Continuous f) (h₀ : |f 0| ≤ R)
    (hProj : ∀ u, ‖(f u : AddCircle L.val)‖ ≤ R) : ∀ u, |f u| ≤ R := by
  intro u
  by_contra hn
  have hu : R < |f u| := lt_of_not_ge hn
  let r := min (|f u|) ((R + L.val / 2) / 2)
  have hr : R < r := lt_min hu (by linarith)
  have hrL : r ≤ L.val / 2 := (min_le_right _ _).trans (by linarith)
  have hImage : OrdConnected (range fun v ↦ |f v|) := (isPreconnected_range hf.abs).ordConnected
  obtain ⟨v, hv⟩ := hImage.out (mem_range_self (0 : Time)) (mem_range_self u)
    ⟨h₀.trans hr.le, min_le_left _ _⟩
  change |f v| = r at hv
  have hEq : ‖(f v : AddCircle L.val)‖ = |f v| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by rw [abs_of_pos L.property, hv]; exact hrL)
  exact (not_lt_of_ge (hProj v)) (by rwa [hEq, hv])

set_option maxHeartbeats 850000 in
theorem torusProjectLocalPosition_liftedFreePosition (L : SideLength) (t : ℝ) (z : Torus L)
    {k : ℕ} (w : CoordinatePaths k) (X : Configuration ⟨k, L⟩) (j : Fin k) (u : Time) :
    torusProjectLocalPosition L z (liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) j u) =
      freeTrajectory k L t w X u j := by
  funext d
  let x := torusLocalPosition L z (X j) d
  let D := Real.sqrt (2 * t) * w (j, d) u
  have hx : (x : AddCircle L.val) + z d = X j d :=
    congrFun (torusProjectLocalPosition_torusLocalPosition L z (X j)) d
  change ((x + D : ℝ) : AddCircle L.val) + z d = X j d + (D : AddCircle L.val)
  rw [AddCircle.coe_add, add_right_comm, hx]

set_option maxHeartbeats 1150000 in
/-- A Euclidean lift starting in the centered chart stays in the
same ball whenever its projected trajectory stays confined there. -/
theorem norm_liftedFreePosition_le_of_confined (L : SideLength) (t : ℝ) (z : Torus L)
    {R : ℝ} (hR : R < L.val / 2) {k : ℕ} (w : CoordinatePaths k) (X : Configuration ⟨k, L⟩)
    (hw : ∀ j : OAI.HardSphere.Direction k, w j 0 = 0) (j : Fin k)
    (hConf : ∀ u, torusDistance L z (freeTrajectory k L t w X u j) ≤ R) (u : Time) :
    ‖liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) j u‖ ≤ R := by
  let x := torusLocalPosition L z (X j)
  let V := liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) j
  have hProj (s : Time) := torusProjectLocalPosition_liftedFreePosition L t z w X j s
  have hInit : V 0 = x := by
    ext d
    change x d + Real.sqrt (2 * t) * w (j, d) 0 = x d
    rw [hw, mul_zero, add_zero]
  have hStart : ‖x‖ ≤ R := by
    rw [norm_torusLocalPosition]
    have h := hConf 0
    have hX : freeTrajectory k L t w X 0 j = X j := by
      funext d
      change X j d + ((Real.sqrt (2 * t) * w (j, d) 0 : ℝ) : AddCircle L.val) = X j d
      rw [hw, mul_zero, AddCircle.coe_zero, add_zero]
    rwa [hX] at h
  have hCoord (d : Fin 3) (s : Time) : |V s d| ≤ R := by
    let F (v : Time) := V v d
    have hF : Continuous F := continuous_const.add ((w (j, d)).continuous.const_mul _)
    have hF₀ : |F 0| ≤ R := by
      change |V 0 d| ≤ R
      rw [hInit]
      exact (abs_position_apply_le_norm x d).trans hStart
    have hFProj (v : Time) : ‖(F v : AddCircle L.val)‖ ≤ R := by
      have hQ := (coordinateDist_le_torusDistance L z (freeTrajectory k L t w X v j) d).trans (hConf v)
      change dist (z d) (freeTrajectory k L t w X v j d) ≤ R at hQ
      rw [← hProj v, dist_comm] at hQ
      change dist (((F v : ℝ) : AddCircle L.val) + z d) (z d) ≤ R at hQ
      rwa [dist_eq_norm, add_sub_cancel_right] at hQ
    exact abs_le_of_circle_norm_le L hR hF hF₀ hFProj s
  have hEq : torusDistance L z (freeTrajectory k L t w X u j) = ‖V u‖ := by
    rw [← hProj u, BoseEinstein.torusDistance_comm L z, torusDistance, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    change dist (((V u d : ℝ) : AddCircle L.val) + z d) (z d) ^ 2 = ‖V u d‖ ^ 2
    rw [dist_eq_norm, add_sub_cancel_right, Real.norm_eq_abs,
      (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
        (by rw [abs_of_pos L.property]; exact (hCoord d u).trans hR.le)]
  exact hEq ▸ hConf u

/-- Pair distances on a confined free path are the Euclidean distances
of its two lifts. -/
theorem liftedPairDistance_eq_torusDistance_of_confined (L : SideLength) (t : ℝ) (z : Torus L)
    {R : ℝ} (hR : 2 * R ≤ L.val / 2) (w : CoordinatePaths 2) (X : Configuration ⟨2, L⟩)
    (hw : ∀ j : OAI.HardSphere.Direction 2, w j 0 = 0)
    (hConf : ∀ u j, torusDistance L z (freeTrajectory 2 L t w X u j) ≤ R) (u : Time) :
    liftedPairDistance t ((w, fun j ↦ torusLocalPosition L z (X j)), u) =
      torusDistance L (freeTrajectory 2 L t w X u 0) (freeTrajectory 2 L t w X u 1) := by
  have hR' : R < L.val / 2 := by linarith [L.property]
  let V (j : Fin 2) := liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) j u
  have hV (j : Fin 2) : ‖V j‖ ≤ R := norm_liftedFreePosition_le_of_confined L t z hR' w X hw j
    (fun s ↦ hConf s j) u
  have hD : ‖V 0 - V 1‖ ≤ L.val / 2 := (norm_sub_le _ _).trans (by linarith [hV 0, hV 1])
  have hEq := torusDistance_projectLocalPosition_eq L z (V 0) (V 1) hD
  change torusDistance L
    (torusProjectLocalPosition L z (liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) 0 u))
    (torusProjectLocalPosition L z (liftedFreePosition t w (fun j ↦ torusLocalPosition L z (X j)) 1 u)) = _ at hEq
  rw [torusProjectLocalPosition_liftedFreePosition, torusProjectLocalPosition_liftedFreePosition] at hEq
  exact hEq.symm

end
end BoseEinstein

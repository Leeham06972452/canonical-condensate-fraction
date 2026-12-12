import BoseEinstein.CanonicalDeletionTerminalCube
import BoseEinstein.DeletionTransportRetainedGeometry
import BoseEinstein.TorusLocalPosition

/-! # Common anchor charts on the terminal cubes -/

namespace BoseEinstein

open Set
open private terminalMeshCoordinate terminalBoundary torusTerminalCubeWidth_nonneg
  from BoseEinstein.CanonicalDeletionTerminalCube
open private norm_addCircle_coe_le_abs from BoseEinstein.TorusUniformMesh

noncomputable section

/-- The diameter of a terminal cube is bounded by twice its side length. -/
theorem torusDistance_le_of_mem_torusTerminalCube (L : SideLength) {m n : ℕ}
    (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) {w : ℝ} (hw : w ≤ 1 / 2)
    {x y : Torus L} (hx : x ∈ torusTerminalCube L site w sub)
    (hy : y ∈ torusTerminalCube L site w sub) :
    torusDistance L x y ≤ 2 * torusTerminalCubeWidth L m n w := by
  let d := torusTerminalCubeWidth L m n w
  have hd : 0 ≤ d := torusTerminalCubeWidth_nonneg L hw
  have hCoord (j : Fin 3) : dist (x j) (y j) ≤ d := by
    let a := terminalMeshCoordinate L (x j)
    let b := terminalMeshCoordinate L (y j)
    let lo := terminalBoundary L (site j) n w (sub j).val
    let hi := terminalBoundary L (site j) n w ((sub j).val + 1)
    have hA : a ∈ Ioc lo hi := mem_univ_pi.mp hx j
    have hB : b ∈ Ioc lo hi := mem_univ_pi.mp hy j
    have hWidth : hi = lo + d := by
      simp only [hi, lo, d, terminalBoundary, Nat.cast_add, Nat.cast_one]
      ring
    have hAbs : |a - b| ≤ d := by
      rw [hWidth] at hA hB
      exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
    have hProj (z : AddCircle L.val) : (terminalMeshCoordinate L z : AddCircle L.val) = z :=
      (AddCircle.equivIoc L.val 0).symm_apply_apply z
    have hDiff : ((a - b : ℝ) : AddCircle L.val) = x j - y j := by
      simp only [AddCircle.coe_sub, a, b, hProj]
    rw [dist_eq_norm, ← hDiff]
    exact (norm_addCircle_coe_le_abs L _).trans hAbs
  unfold torusDistance
  apply (Real.sqrt_le_left (mul_nonneg (by norm_num) hd)).mpr
  calc
    _ ≤ ∑ _j : Fin 3, d ^ 2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2
    _ ≤ (2 * d) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg d]

/-- Every point in the terminal cube belongs to its original mesh site. -/
theorem torusTerminalCube_subset_meshCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) :
    torusTerminalCube L site w sub ⊆ torusMeshCell L site := by
  apply Subset.trans ?_ (torusTrimmedMeshCell_subset L hm site hw)
  rw [← iUnion_torusTerminalCube_eq_trimmed L hn site hw']
  exact subset_iUnion (fun j ↦ torusTerminalCube L site w j) sub

/-- The two retained anchors are uniformly close to all terminal endpoints
in their home site, including when the two anchors straddle a torus seam. -/
theorem terminalCube_retainedAnchors_distance_le (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) (a : Fin 2 → Torus L)
    (hHome : a 0 ∈ torusMeshCell L site) (hPair : torusDistance L (a 0) (a 1) ≤ torusMeshWidth L m) :
    ∀ i x, x ∈ torusTerminalCube L site w sub → torusDistance L (a i) x ≤ 4 * torusMeshWidth L m := by
  intro i x hx
  have h := retainedAnchors_distance_le_of_mem_home_or_face L hm hHome
    (torusTerminalCube_subset_meshCell L hm hn site sub hw hw' hx) (Or.inl rfl) hPair
  fin_cases i
  · exact h.1
  · exact h.2

/-- The centered lifts are quarter-box displacements, and differences of
those displacements within a terminal cube recover the physical distance. -/
theorem terminalCube_anchorLift_bounds (L : SideLength) {m n : ℕ}
    (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) {w r : ℝ} (hw : w ≤ 1 / 2)
    (hLarge : 4 * r ≤ L.val / 4) (anchor : Torus L)
    (hNear : ∀ x ∈ torusTerminalCube L site w sub, torusDistance L anchor x ≤ 4 * r) :
    let z := torusLocalPosition L anchor
    (∀ x ∈ torusTerminalCube L site w sub, ‖z x‖ ≤ 4 * r ∧ ∀ j, |z x j| ≤ L.val / 4) ∧
      (∀ x ∈ torusTerminalCube L site w sub, ∀ y ∈ torusTerminalCube L site w sub,
        ‖z x - z y‖ ≤ 2 * torusTerminalCubeWidth L m n w) := by
  intro z
  constructor
  · intro x hx
    have hNorm : ‖z x‖ ≤ 4 * r := (norm_torusLocalPosition L anchor x).trans_le (hNear x hx)
    exact ⟨hNorm, fun j ↦ (abs_position_apply_le_norm _ j).trans (hNorm.trans hLarge)⟩
  · intro x hx y hy
    have hLarge' : 2 * (4 * r) ≤ L.val / 2 := by linarith
    change ‖torusLocalPosition L anchor x - torusLocalPosition L anchor y‖ ≤ _
    rw [← torusDistance_eq_norm_torusLocalPosition_sub L anchor x y hLarge' (hNear x hx) (hNear y hy)]
    exact torusDistance_le_of_mem_torusTerminalCube L site sub hw hx hy

end
end BoseEinstein

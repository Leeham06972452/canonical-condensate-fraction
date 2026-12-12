import BoseEinstein.DeletionTransportTorusExclusions

/-! # Distances from retained anchors to a home or face neighbor -/

namespace BoseEinstein

open Set GoodSiteRouting

noncomputable section

private theorem circle_dist_coe_le_abs_sub (L : SideLength) (u v : ℝ) :
    dist (u : AddCircle L.val) (v : AddCircle L.val) ≤ |u - v| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  by_cases h : |u - v| ≤ L.val / 2
  · exact ((AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by simpa only [abs_of_pos L.property] using h)).le
  · exact (AddCircle.norm_le_half_period L.val L.property.ne').trans
      (by simpa only [abs_of_pos L.property] using le_of_lt (lt_of_not_ge h))

private def retainedMeshLift (L : SideLength) (z : AddCircle L.val) : ℝ :=
  ((AddCircle.equivIoc L.val 0) z).val

private theorem retainedMeshLift_project (L : SideLength) (z : AddCircle L.val) :
    (retainedMeshLift L z : AddCircle L.val) = z :=
  (AddCircle.equivIoc L.val 0).symm_apply_apply z

private theorem retainedMeshLift_mem (L : SideLength) {m : ℕ}
    {i : Child m} {x : Torus L} (hx : x ∈ torusMeshCell L i) (a : Fin 3) :
    retainedMeshLift L (x a) ∈ Ioc (torusMeshWidth L m * (i a).val)
      (torusMeshWidth L m * (i a).val + torusMeshWidth L m) := by
  have h := mem_univ_pi.mp hx a
  change retainedMeshLift L (x a) ∈
    Ioc (torusMeshWidth L m * (i a).val) (torusMeshWidth L m * (((i a).val + 1 : ℕ) : ℝ)) at h
  simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using h

private theorem retainedMeshDist_le_of_coord_eq (L : SideLength) {m : ℕ} {i j : Child m}
    {x y : Torus L} (hx : x ∈ torusMeshCell L i) (hy : y ∈ torusMeshCell L j)
    (a : Fin 3) (hEq : i a = j a) : dist (x a) (y a) ≤ torusMeshWidth L m := by
  have h₁ := retainedMeshLift_mem L hx a
  have h₂ := retainedMeshLift_mem L hy a
  rw [← hEq] at h₂
  rw [← retainedMeshLift_project L (x a), ← retainedMeshLift_project L (y a)]
  refine (circle_dist_coe_le_abs_sub L _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
  · linarith only [h₁.1, h₂.2]
  · linarith only [h₁.2, h₂.1]

private theorem retainedMeshDist_le_of_forward (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Child m} {x y : Torus L} (hx : x ∈ torusMeshCell L i) (hy : y ∈ torusMeshCell L j)
    (a : Fin 3) (hStep : (i a).val + 1 = (j a).val ∨ ((i a).val + 1 = m ∧ (j a).val = 0)) :
    dist (x a) (y a) ≤ 2 * torusMeshWidth L m := by
  let r := torusMeshWidth L m
  let u := retainedMeshLift L (x a)
  let v := retainedMeshLift L (y a)
  have hu : u ∈ Ioc (r * (i a).val) (r * (i a).val + r) := retainedMeshLift_mem L hx a
  have hv : v ∈ Ioc (r * (j a).val) (r * (j a).val + r) := retainedMeshLift_mem L hy a
  have hr : 0 ≤ r := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have huP : (u : AddCircle L.val) = x a := retainedMeshLift_project L (x a)
  have hvP : (v : AddCircle L.val) = y a := retainedMeshLift_project L (y a)
  rcases hStep with h | ⟨h, hz⟩
  · have hCast : ((i a).val : ℝ) + 1 = (j a).val := by exact_mod_cast h
    have hShift : r * (j a).val = r * (i a).val + r := by rw [← hCast, mul_add, mul_one]
    rw [← huP, ← hvP]
    refine (circle_dist_coe_le_abs_sub L u v).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [hu.1, hv.2, hShift]
    · linarith only [hu.2, hv.1, hShift, hr]
  · have hCast : ((i a).val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h
    have hrm : r * (m : ℝ) = L.val := div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
    have hShift : r * (i a).val + r = L.val := by
      calc
        _ = r * ((i a).val + (1 : ℝ)) := by rw [mul_add, mul_one]
        _ = _ := by rw [hCast, hrm]
    have hvP' : (↑(v + L.val) : AddCircle L.val) = y a := (AddCircle.coe_add_period L.val v).trans hvP
    rw [hz, Nat.cast_zero, mul_zero, zero_add] at hv
    rw [← huP, ← hvP']
    refine (circle_dist_coe_le_abs_sub L u (v + L.val)).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [hu.1, hv.2, hShift]
    · linarith only [hu.2, hv.1, hShift, hr]

/-- One coordinate crosses a face, possibly at the periodic seam. Its
distance costs at most two widths and each transverse coordinate costs at
most one width. -/
theorem torusDistance_le_of_mem_faceAdjacentCells (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Child m} (hAdj : (periodicGrid m).Adj i j) {x y : Torus L}
    (hx : x ∈ torusMeshCell L i) (hy : y ∈ torusMeshCell L j) :
    torusDistance L x y ≤ 3 * torusMeshWidth L m := by
  obtain ⟨_, a, hStep, hOther⟩ := hAdj
  let r := torusMeshWidth L m
  have hr : 0 ≤ r := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have hA : dist (x a) (y a) ≤ 2 * r := by
    rcases hStep with h | h
    · exact retainedMeshDist_le_of_forward L hm hx hy a h
    · rw [dist_comm]
      exact retainedMeshDist_le_of_forward L hm hy hx a h
  have hOther' (b : Fin 3) (hb : b ≠ a) : dist (x b) (y b) ≤ r :=
    retainedMeshDist_le_of_coord_eq L hx hy b (hOther b hb)
  have hSq : (∑ b : Fin 3, dist (x b) (y b) ^ 2) ≤ (3 * r) ^ 2 := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
    calc
      _ ≤ (∑ b ∈ Finset.univ.erase a, r ^ 2) + (2 * r) ^ 2 :=
        add_le_add (Finset.sum_le_sum fun b hb ↦
          pow_le_pow_left₀ dist_nonneg (hOther' b (Finset.mem_erase.mp hb).1) 2)
          (pow_le_pow_left₀ dist_nonneg hA 2)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a)]
        norm_num
        nlinarith only [sq_nonneg r]
  unfold torusDistance
  exact (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) hr))

/-- Points in the retained pair's home or a periodic face neighbor lie
within four widths of both anchors. -/
theorem retainedAnchors_distance_le_of_mem_home_or_face (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Child m} {a b x : Torus L} (ha : a ∈ torusMeshCell L i) (hx : x ∈ torusMeshCell L j)
    (hHome : i = j ∨ (periodicGrid m).Adj i j) (hRetained : torusDistance L a b ≤ torusMeshWidth L m) :
    torusDistance L a x ≤ 4 * torusMeshWidth L m ∧
      torusDistance L b x ≤ 4 * torusMeshWidth L m := by
  have hr : 0 ≤ torusMeshWidth L m := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have h : torusDistance L a x ≤ 3 * torusMeshWidth L m := by
    rcases hHome with rfl | hAdj
    · exact torusDistance_le_of_mem_torusMeshCell L hm i ha hx
    · exact torusDistance_le_of_mem_faceAdjacentCells L hm hAdj ha hx
  have hba : torusDistance L b a ≤ torusMeshWidth L m := by rwa [torusDistance_comm L b a]
  have hh := (torusDistance_triangle L b a x).trans (add_le_add hba h)
  exact ⟨by linarith, by linarith⟩

end
end BoseEinstein

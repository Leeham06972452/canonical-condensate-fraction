import BoseEinstein.PinnedBridgeMultistep
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-!
# Uniform approximation by mesh observations

If the bridge increments and sub-bridge deviations are small on a fine
mesh, the path is uniformly close to a target with the same endpoints.
-/

namespace BoseEinstein

open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open Set
noncomputable section

private theorem meshTime_first_zero (M : ℕ) : meshTime (0 : Fin (M + 1)) 0 = 0 := by
  apply Subtype.ext
  simp [meshTime]

private theorem meshTime_last_one (M : ℕ) : meshTime (Fin.last M) 1 = 1 := by
  apply Subtype.ext
  simp only [meshTime, Fin.val_last, show ((1 : Time) : ℝ) = 1 from rfl, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity : (M : ℝ) + 1 ≠ 0)

private theorem meshTime_dist_le {N : ℕ} (j : Fin N) (u v : Time) :
    dist (meshTime j u) (meshTime j v) ≤ (N : ℝ)⁻¹ := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  change |((j.val : ℝ) + u.val) / (N : ℝ) - ((j.val : ℝ) + v.val) / (N : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hN, ← one_div]
  apply (div_le_div_iff_of_pos_right hN).mpr
  apply abs_le.mpr
  exact ⟨by linarith [u.property.1, v.property.2], by linarith [u.property.2, v.property.1]⟩

set_option maxHeartbeats 950000 in
/-- Mesh increments and short sub-bridge deviations imply a sup-norm
bound for paths with matching endpoints. -/
theorem dist_bridge_le_of_mesh_deviations (M : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hδN : ((M + 1 : ℕ) : ℝ) * δ ≤ r)
    (f g : C(Time, ℝ)) (h₀ : f 0 = g 0) (h₁ : f 1 = g 1)
    (hSteps : ∀ j : Fin M,
      |bridgeAllStepDisp (2 * ((M + 1 : ℕ) : ℝ))⁻¹ f j.castSucc -
        bridgeAllStepDisp (2 * ((M + 1 : ℕ) : ℝ))⁻¹ g j.castSucc| ≤ δ)
    (hPieces : ∀ j : Fin (M + 1), ‖bridgeStepPiece f j‖ ≤ r)
    (hMod : ∀ s t : Time, dist s t ≤ ((M + 1 : ℕ) : ℝ)⁻¹ → |g s - g t| ≤ r) :
    dist f g ≤ 3 * r := by
  let N : ℝ := ((M + 1 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hs : Real.sqrt (2 * (N * (2 * N)⁻¹)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hN.ne'), Real.sqrt_one]
  have hStep (j : Fin M) :
      |(f (meshTime j.castSucc 1) - g (meshTime j.castSucc 1)) -
        (f (meshTime j.castSucc 0) - g (meshTime j.castSucc 0))| ≤ δ := by
    have h := hSteps j
    change |Real.sqrt (2 * (N * (2 * N)⁻¹)) * (f (meshTime j.castSucc 1) - f (meshTime j.castSucc 0)) -
      Real.sqrt (2 * (N * (2 * N)⁻¹)) * (g (meshTime j.castSucc 1) - g (meshTime j.castSucc 0))| ≤ δ at h
    rw [hs, one_mul, one_mul] at h
    convert h using 2
    ring
  have hStart (j : Fin (M + 1)) :
      |f (meshTime j 0) - g (meshTime j 0)| ≤ (j.val : ℝ) * δ := by
    induction j using Fin.induction with
    | zero => rw [meshTime_first_zero, h₀, sub_self, abs_zero, Fin.val_zero, Nat.cast_zero, zero_mul]
    | succ j ih =>
      rw [← meshTime_castSucc_one_eq_succ_zero]
      let X := f (meshTime j.castSucc 1) - g (meshTime j.castSucc 1)
      let Y := f (meshTime j.castSucc 0) - g (meshTime j.castSucc 0)
      change |X| ≤ (j.succ.val : ℝ) * δ
      calc
        _ = |Y + (X - Y)| := by rw [add_comm Y, sub_add_cancel]
        _ ≤ |Y| + |X - Y| := abs_add_le _ _
        _ ≤ (j.castSucc.val : ℝ) * δ + δ := add_le_add ih (hStep j)
        _ = _ := by simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hStart₀ (j : Fin (M + 1)) : |f (meshTime j 0) - g (meshTime j 0)| ≤ r :=
    (hStart j).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) hδ).trans hδN)
  have hEnd₀ (j : Fin (M + 1)) : |f (meshTime j 1) - g (meshTime j 1)| ≤ r := by
    by_cases hj : j.val = M
    · have he : j = Fin.last M := Fin.ext hj
      rw [he, meshTime_last_one, h₁, sub_self, abs_zero]
      exact hr.le
    · let i : Fin M := ⟨j.val, by omega⟩
      have he : j = i.castSucc := Fin.ext rfl
      rw [he, meshTime_castSucc_one_eq_succ_zero]
      exact hStart₀ i.succ
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ 3 * r)).mpr
  intro v
  obtain ⟨j, u, rfl⟩ := OAI.HardSphere.Bridge.mesh_covers (Nat.succ_pos M) v
  let s := (u : ℝ)
  let R := f (meshTime j u) - (1 - s) * f (meshTime j 0) - s * f (meshTime j 1)
  have hs₀ : 0 ≤ s := u.property.1
  have hs₁ : s ≤ 1 := u.property.2
  have hOne : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by
    dsimp only [N]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le M))
  have hR : |R| ≤ r := by
    have h := (ContinuousMap.norm_coe_le_norm (bridgeStepPiece f j) u).trans (hPieces j)
    change |Real.sqrt N * R| ≤ r at h
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)] at h
    exact (le_mul_of_one_le_left (abs_nonneg R) hOne).trans h
  have convex_abs (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) : |(1 - s) * x + s * y| ≤ r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs₁), abs_of_nonneg hs₀]
    have h := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs₁))
      (mul_le_mul_of_nonneg_left hy hs₀)
    simpa only [← add_mul, sub_add_cancel, one_mul] using h
  let X := (1 - s) * (f (meshTime j 0) - g (meshTime j 0)) + s * (f (meshTime j 1) - g (meshTime j 1))
  let Y := (1 - s) * (g (meshTime j 0) - g (meshTime j u)) + s * (g (meshTime j 1) - g (meshTime j u))
  have hX : |X| ≤ r := convex_abs _ _ (hStart₀ j) (hEnd₀ j)
  have hY : |Y| ≤ r := convex_abs _ _
    (hMod _ _ (meshTime_dist_le j 0 u)) (hMod _ _ (meshTime_dist_le j 1 u))
  rw [Real.dist_eq]
  calc
    _ = |R + X + Y| := by dsimp only [R, X, Y]; congr 1; ring
    _ ≤ (|R| + |X|) + |Y| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

end
end BoseEinstein

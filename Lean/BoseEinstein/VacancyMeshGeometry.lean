import BoseEinstein.TorusUniformMesh

/-!
# A separated grid of vacancy sites

The centers of the periodic mesh are separated by its width. Choosing
width between ten and twenty core radii gives the required site density.
-/

namespace BoseEinstein

noncomputable section

/-- The centers of the equal cubic cells on the torus. -/
def torusMeshCenter (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) : Torus L :=
  fun j ↦ ((torusMeshWidth L m * ((i j).val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)

private theorem meshCenter_coordinate_dist_ge_of_lt (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i j : Fin m) (hij : i < j) :
    torusMeshWidth L m ≤ dist
      ((torusMeshWidth L m * (j.val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val)
      ((torusMeshWidth L m * (i.val + 1 / 2 : ℝ) : ℝ) : AddCircle L.val) := by
  let d := torusMeshWidth L m
  let x := d * ((j.val : ℝ) - (i.val : ℝ))
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd : 0 < d := div_pos L.property hmR
  have hL : d * (m : ℝ) = L.val := div_mul_cancel₀ _ hmR.ne'
  have hGap₀ : 1 ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith
  have hGap₁ : (j.val : ℝ) - (i.val : ℝ) ≤ (m : ℝ) - 1 := by
    have h : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hx₀ : d ≤ x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hGap₀ hd.le
  have hx₁ : x ≤ L.val - d := by
    dsimp only [x]
    simpa only [mul_sub d (m : ℝ) 1, hL, mul_one] using mul_le_mul_of_nonneg_left hGap₁ hd.le
  have hn : (torusMeshWidth L m * (j.val + 1 / 2 : ℝ)) -
      (torusMeshWidth L m * (i.val + 1 / 2 : ℝ)) = x := by
    dsimp only [x, d]
    ring
  rw [dist_eq_norm, ← AddCircle.coe_sub, hn]
  by_cases h : x ≤ L.val / 2
  · have hx := hd.le.trans hx₀
    rw [(AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2 (by simpa only [abs_of_pos L.property, abs_of_nonneg hx] using h),
      abs_of_nonneg hx]
    exact hx₀
  · have hRep : ((x - L.val : ℝ) : AddCircle L.val) = (x : AddCircle L.val) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← hRep, (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2]
    · rw [abs_of_nonpos (by linarith : x - L.val ≤ 0)]
      linarith
    · rw [abs_of_pos L.property]
      exact abs_le.mpr ⟨by linarith [lt_of_not_ge h], by linarith⟩

/-- Distinct cubic mesh centers are separated by at least the width. -/
theorem torusMeshWidth_le_dist_centers (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Fin 3 → Fin m} (hij : i ≠ j) :
    torusMeshWidth L m ≤ torusDistance L (torusMeshCenter L i) (torusMeshCenter L j) := by
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
    by_contra! h
    exact hij (funext h)
  have hCoord : torusMeshWidth L m ≤ dist (torusMeshCenter L i k) (torusMeshCenter L j k) := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [dist_comm]
      exact meshCenter_coordinate_dist_ge_of_lt L hm (i k) (j k) h
    · exact meshCenter_coordinate_dist_ge_of_lt L hm (j k) (i k) h
  have hw : 0 ≤ torusMeshWidth L m := div_nonneg L.property.le (Nat.cast_nonneg _)
  unfold torusDistance
  apply (Real.le_sqrt hw (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))).mpr
  exact (pow_le_pow_left₀ hw hCoord 2).trans (Finset.single_le_sum
    (fun q (_ : q ∈ Finset.univ) ↦ sq_nonneg (dist (torusMeshCenter L i q) (torusMeshCenter L j q)))
    (Finset.mem_univ k))

/-- On a large side there is a periodic grid with spacing at least
ten core radii and a number of sites proportional to the volume. -/
theorem exists_vacancy_mesh (L : SideLength) {a : ℝ} (ha : 0 < a) (hL : 20 * a ≤ L.val) :
    ∃ m : ℕ, 0 < m ∧
      (∀ i j : Fin 3 → Fin m, i ≠ j → 10 * a ≤ torusDistance L (torusMeshCenter L i) (torusMeshCenter L j)) ∧
      L.val ^ 3 / (20 * a) ^ 3 ≤ (Fintype.card (Fin 3 → Fin m) : ℝ) ∧
      (Fintype.card (Fin 3 → Fin m) : ℝ) ≤ L.val ^ 3 / (10 * a) ^ 3 := by
  obtain ⟨m, hm, hlo, hhi⟩ := exists_torusMeshWidth_between L (show 0 < 80 * a by positivity)
    (show 80 * a / 4 ≤ L.val by linarith)
  have hlo' : 10 * a ≤ torusMeshWidth L m := by linarith
  have hhi' : torusMeshWidth L m ≤ 20 * a := by linarith
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL₁ : (10 * a) * (m : ℝ) ≤ L.val := (le_div_iff₀ hmR).mp hlo'
  have hL₂ : L.val ≤ (20 * a) * (m : ℝ) := (div_le_iff₀ hmR).mp hhi'
  refine ⟨m, hm, fun i j hij ↦ hlo'.trans (torusMeshWidth_le_dist_centers L hm hij), ?_, ?_⟩
  all_goals simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  · apply (div_le_iff₀ (by positivity : 0 < (20 * a) ^ 3)).mpr
    rw [mul_comm ((m : ℝ) ^ 3), ← mul_pow]
    exact pow_le_pow_left₀ L.property.le hL₂ 3
  · apply (le_div_iff₀ (by positivity : 0 < (10 * a) ^ 3)).mpr
    rw [mul_comm ((m : ℝ) ^ 3), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hL₁ 3

end
end BoseEinstein

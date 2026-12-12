import BoseEinstein.HardSpherePacking

/-!
# Tiling with fixed gaps

The pitch equals the trial-cell side plus the prescribed gap. Counting
the rows by floors gives the occupied volume fraction, and using half a
gap at each seam keeps different tiles separated on the torus.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

theorem addCircle_dist_ge_of_gap (L : SideLength) {x y g : ℝ}
    (hxy : g ≤ y - x) (hyx : y - x ≤ L.val - g) :
    g ≤ dist (x : AddCircle L.val) (y : AddCircle L.val) := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  let z : ℤ := round (L.val⁻¹ * (y - x))
  change g ≤ |y - x - (z : ℝ) * L.val|
  by_cases hz : 0 < z
  · have hz₁ : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have h := mul_le_mul_of_nonneg_right hz₁ L.property.le
    exact (by linarith : g ≤ -(y - x - (z : ℝ) * L.val)).trans (neg_le_abs _)
  · have hz₀ : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hz)
    have h := mul_nonpos_of_nonpos_of_nonneg hz₀ L.property.le
    exact (by linarith : g ≤ y - x - (z : ℝ) * L.val).trans (le_abs_self _)

/-- A cell in a row, with half a gap before the first tile in the row. -/
def cuttingTileInterval {m : ℕ} (offset s g : ℝ) (i : Fin m) : Set ℝ :=
  Icc (offset + (i.val : ℝ) * (s + g) + g / 2) (offset + (i.val : ℝ) * (s + g) + g / 2 + s)

/-- A rectangular grid of congruent cubic tiles on the position torus. -/
def cuttingTile (L : SideLength) (s g : ℝ) (offset : Fin 3 → ℝ)
    {m : Fin 3 → ℕ} (i : ∀ j, Fin (m j)) : Set (Torus L) :=
  {X | ∃ x : Fin 3 → ℝ, ∀ j, x j ∈ cuttingTileInterval (offset j) s g (i j) ∧
    (x j : AddCircle L.val) = X j}

private theorem cuttingTileInterval_interior (L : SideLength) {s g offset : ℝ} {m : ℕ}
    (hP : 0 ≤ s + g) (ho : 0 ≤ offset) (hS : offset + (m : ℝ) * (s + g) ≤ L.val)
    (i : Fin m) {x : ℝ} (hx : x ∈ cuttingTileInterval offset s g i) :
    g / 2 ≤ x ∧ x ≤ L.val - g / 2 := by
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi hP
  have hx₀ := hx.1
  have hx₁ := hx.2
  change offset + (i.val : ℝ) * (s + g) + g / 2 ≤ x at hx₀
  change x ≤ offset + (i.val : ℝ) * (s + g) + g / 2 + s at hx₁
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i.val) hP], by nlinarith⟩

private theorem cuttingTileInterval_ordered_gap {s g offset : ℝ} {m : ℕ}
    (hP : 0 ≤ s + g) {i j : Fin m} (hij : i < j)
    {x y : ℝ} (hx : x ∈ cuttingTileInterval offset s g i) (hy : y ∈ cuttingTileInterval offset s g j) :
    g ≤ y - x := by
  have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have h := mul_le_mul_of_nonneg_right hi hP
  have hx₁ := hx.2
  have hy₀ := hy.1
  change x ≤ offset + (i.val : ℝ) * (s + g) + g / 2 + s at hx₁
  change offset + (j.val : ℝ) * (s + g) + g / 2 ≤ y at hy₀
  nlinarith

/-- Points in distinct tiles are separated by the full gap, including across the torus seam. -/
theorem torusDistance_ge_of_distinct_cuttingTiles (L : SideLength) {s g : ℝ} (hP : 0 ≤ s + g)
    {offset : Fin 3 → ℝ} {m : Fin 3 → ℕ} (ho : ∀ j, 0 ≤ offset j)
    (hS : ∀ j, offset j + (m j : ℝ) * (s + g) ≤ L.val)
    {i k : ∀ j, Fin (m j)} (hik : i ≠ k) {X Y : Torus L}
    (hX : X ∈ cuttingTile L s g offset i) (hY : Y ∈ cuttingTile L s g offset k) :
    g ≤ torusDistance L X Y := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  obtain ⟨j, hj⟩ : ∃ j, i j ≠ k j := by
    by_contra! hall
    exact hik (funext hall)
  have hx' := cuttingTileInterval_interior L hP (ho j) (hS j) (i j) (hx j).1
  have hy' := cuttingTileInterval_interior L hP (ho j) (hS j) (k j) (hy j).1
  have hd : g ≤ dist (X j) (Y j) := by
    rw [← (hx j).2, ← (hy j).2]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact addCircle_dist_ge_of_gap L (cuttingTileInterval_ordered_gap hP hlt (hx j).1 (hy j).1)
        (by linarith [hx'.1, hy'.2])
    · rw [dist_comm]
      exact addCircle_dist_ge_of_gap L (cuttingTileInterval_ordered_gap hP hgt (hy j).1 (hx j).1)
        (by linarith [hy'.1, hx'.2])
  have hsq := Finset.single_le_sum (f := fun k : Fin 3 ↦ dist (X k) (Y k) ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact hd.trans (by simpa only [Real.sqrt_sq dist_nonneg, torusDistance] using Real.sqrt_le_sqrt hsq)

theorem tendsto_cuttingTiles_per_side {s g a : ℝ} (hP : 0 < s + g) (ha : 0 ≤ a) :
    Tendsto (fun L : ℝ ↦ ((⌊a * L / (s + g)⌋₊ : ℕ) : ℝ) / L) atTop (𝓝 (a / (s + g))) := by
  have hHi : ∀ᶠ L : ℝ in atTop, ((⌊a * L / (s + g)⌋₊ : ℕ) : ℝ) / L ≤ a / (s + g) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hf := Nat.floor_le (div_nonneg (mul_nonneg ha hL.le) hP.le)
    apply (div_le_iff₀ hL).mpr
    convert hf using 1
    ring
  have hLo : ∀ᶠ L : ℝ in atTop, a / (s + g) - L⁻¹ ≤ ((⌊a * L / (s + g)⌋₊ : ℕ) : ℝ) / L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hf := Nat.lt_floor_add_one (a * L / (s + g))
    have hf' := div_lt_div_of_pos_right hf hL
    rw [add_div, one_div] at hf'
    have hEq : a * L / (s + g) / L = a / (s + g) := by field_simp [hL.ne']
    rw [hEq] at hf'
    linarith
  have hInv : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hBot : Tendsto (fun L : ℝ ↦ a / (s + g) - L⁻¹) atTop (𝓝 (a / (s + g))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hBot tendsto_const_nhds hLo hHi

end
end BoseEinstein

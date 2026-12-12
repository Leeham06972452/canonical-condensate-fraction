import BoseEinstein.CuttingTilingGeometry
import BoseEinstein.CuttingPlacedDirichletWave

/-!
# Rectangular grids in adjacent slabs of a receiving torus
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private def cuttingSlabAxisSpan (L fraction : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then fraction * L else L

private def cuttingSlabAxisOffset (L start : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then start * L else 0

/-- Number of tiles along each axis of a slab, including the prescribed gaps. -/
def cuttingSlabTileCount (L fraction s gap : ℝ) (j : Fin 3) : ℕ :=
  ⌊cuttingSlabAxisSpan L fraction j / (s + gap)⌋₊

/-- The finite grid indexing the translated source cubes in a slab. -/
abbrev CuttingSlabGrid (L fraction s gap : ℝ) :=
  ∀ j : Fin 3, Fin (cuttingSlabTileCount L fraction s gap j)

/-- Origin of a potential tile in the slab. -/
def cuttingSlabTileOrigin (L start fraction s gap : ℝ) (i : CuttingSlabGrid L fraction s gap) :
    Fin 3 → ℝ :=
  fun j ↦ cuttingSlabAxisOffset L start j + (i j).val * (s + gap) + gap / 2

private theorem cuttingSlabAxisSpan_nonneg (L fraction : ℝ) (hL : 0 ≤ L) (hFraction : 0 ≤ fraction)
    (j : Fin 3) : 0 ≤ cuttingSlabAxisSpan L fraction j := by
  by_cases h : j = 0 <;> simp [cuttingSlabAxisSpan, h, hL, mul_nonneg hFraction hL]

private theorem cuttingSlabAxisOffset_nonneg (L start : ℝ) (hL : 0 ≤ L) (hStart : 0 ≤ start)
    (j : Fin 3) : 0 ≤ cuttingSlabAxisOffset L start j := by
  by_cases h : j = 0 <;> simp [cuttingSlabAxisOffset, h, mul_nonneg hStart hL]

private theorem cuttingSlabAxis_end_le (L start fraction : ℝ) (hL : 0 ≤ L) (hFit : start + fraction ≤ 1)
    (j : Fin 3) : cuttingSlabAxisOffset L start j + cuttingSlabAxisSpan L fraction j ≤ L := by
  by_cases h : j = 0
  · simp only [cuttingSlabAxisOffset, cuttingSlabAxisSpan, h, ite_true, ← add_mul]
    exact (mul_le_mul_of_nonneg_right hFit hL).trans_eq (one_mul L)
  · simp only [cuttingSlabAxisOffset, cuttingSlabAxisSpan, h, ite_false, zero_add, le_refl]

private theorem cuttingSlabTileCount_pitch_le (L fraction s gap : ℝ) (hL : 0 ≤ L)
    (hFraction : 0 ≤ fraction) (hPitch : 0 < s + gap) (j : Fin 3) :
    (cuttingSlabTileCount L fraction s gap j : ℝ) * (s + gap) ≤ cuttingSlabAxisSpan L fraction j :=
  (le_div_iff₀ hPitch).1 (Nat.floor_le (div_nonneg (cuttingSlabAxisSpan_nonneg L fraction hL hFraction j) hPitch.le))

private theorem cuttingSlabTile_coord_bounds (L start fraction s gap : ℝ) (hL : 0 ≤ L) (hFraction : 0 ≤ fraction)
    (hPitch : 0 < s + gap) (i : CuttingSlabGrid L fraction s gap) {X : Fin 3 → ℝ}
    (hX : X ∈ cuttingPlacedCube (cuttingSlabTileOrigin L start fraction s gap i) s) (j : Fin 3) :
    cuttingSlabAxisOffset L start j + gap / 2 ≤ X j ∧
      X j ≤ cuttingSlabAxisOffset L start j + cuttingSlabAxisSpan L fraction j - gap / 2 := by
  have h₁ : cuttingSlabAxisOffset L start j + (i j).val * (s + gap) + gap / 2 ≤ X j := hX.1 j
  have h₂ : X j ≤ cuttingSlabAxisOffset L start j + (i j).val * (s + gap) + gap / 2 + s := hX.2 j
  have hi : ((i j).val : ℝ) + 1 ≤ (cuttingSlabTileCount L fraction s gap j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  have h := (mul_le_mul_of_nonneg_right hi hPitch.le).trans
    (cuttingSlabTileCount_pitch_le L fraction s gap hL hFraction hPitch j)
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (i j).val) hPitch.le], by linarith⟩

/-- Every tile is inside the receiving chart with half a gap before the seam. -/
theorem cuttingSlabTile_chart_bounds (L start fraction s gap : ℝ)
    (hL : 0 ≤ L) (hStart : 0 ≤ start) (hFraction : 0 ≤ fraction) (hFit : start + fraction ≤ 1)
    (hPitch : 0 < s + gap) (i : CuttingSlabGrid L fraction s gap) {X : Fin 3 → ℝ}
    (hX : X ∈ cuttingPlacedCube (cuttingSlabTileOrigin L start fraction s gap i) s) (j : Fin 3) :
    gap / 2 ≤ X j ∧ X j ≤ L - gap / 2 := by
  have h := cuttingSlabTile_coord_bounds L start fraction s gap hL hFraction hPitch i hX j
  exact ⟨by linarith only [h.1, cuttingSlabAxisOffset_nonneg L start hL hStart j],
    by linarith only [h.2, cuttingSlabAxis_end_le L start fraction hL hFit j]⟩

/-- Two different grid sites within one slab are at least one gap apart. -/
theorem torusDistance_ge_between_cuttingSlabTiles (L : SideLength) {start fraction s gap : ℝ}
    (hStart : 0 ≤ start) (hFraction : 0 ≤ fraction) (hFit : start + fraction ≤ 1)
    (hPitch : 0 < s + gap) {i k : CuttingSlabGrid L.val fraction s gap} (hik : i ≠ k)
    {X Y : Fin 3 → ℝ}
    (hX : X ∈ cuttingPlacedCube (cuttingSlabTileOrigin L.val start fraction s gap i) s)
    (hY : Y ∈ cuttingPlacedCube (cuttingSlabTileOrigin L.val start fraction s gap k) s) :
    gap ≤ torusDistance L (fun j ↦ (X j : AddCircle L.val)) (fun j ↦ (Y j : AddCircle L.val)) := by
  let m := cuttingSlabTileCount L.val fraction s gap
  let δ := cuttingSlabAxisOffset L.val start
  have hOff (j : Fin 3) : 0 ≤ δ j := cuttingSlabAxisOffset_nonneg L.val start L.property.le hStart j
  have hFit' (j : Fin 3) : δ j + (m j : ℝ) * (s + gap) ≤ L.val := by
    exact (add_le_add (le_rfl : δ j ≤ δ j)
      (cuttingSlabTileCount_pitch_le L.val fraction s gap L.property.le hFraction hPitch j)).trans
        (cuttingSlabAxis_end_le L.val start fraction L.property.le hFit j)
  have hXt : (fun j ↦ (X j : AddCircle L.val)) ∈ cuttingTile L s gap δ i :=
    ⟨X, fun j ↦ ⟨⟨hX.1 j, hX.2 j⟩, rfl⟩⟩
  have hYt : (fun j ↦ (Y j : AddCircle L.val)) ∈ cuttingTile L s gap δ k :=
    ⟨Y, fun j ↦ ⟨⟨hY.1 j, hY.2 j⟩, rfl⟩⟩
  exact torusDistance_ge_of_distinct_cuttingTiles L hPitch.le hOff hFit' hik hXt hYt

/-- The full separation remains between grids of different pitches in
ordered, nonoverlapping slabs. -/
theorem torusDistance_ge_between_cuttingSlabs (L : SideLength) {start start' fraction fraction' s s' gap : ℝ}
    (hStart : 0 ≤ start) (hStart' : 0 ≤ start') (hFraction : 0 ≤ fraction) (hFraction' : 0 ≤ fraction')
    (hFit : start + fraction ≤ 1) (hFit' : start' + fraction' ≤ 1)
    (hOrder : start + fraction ≤ start') (hPitch : 0 < s + gap) (hPitch' : 0 < s' + gap)
    (i : CuttingSlabGrid L.val fraction s gap) (j : CuttingSlabGrid L.val fraction' s' gap)
    {X Y : Fin 3 → ℝ}
    (hX : X ∈ cuttingPlacedCube (cuttingSlabTileOrigin L.val start fraction s gap i) s)
    (hY : Y ∈ cuttingPlacedCube (cuttingSlabTileOrigin L.val start' fraction' s' gap j) s') :
    gap ≤ torusDistance L (fun d ↦ (X d : AddCircle L.val)) (fun d ↦ (Y d : AddCircle L.val)) := by
  have hX0 := cuttingSlabTile_coord_bounds L.val start fraction s gap L.property.le hFraction hPitch i hX 0
  have hY0 := cuttingSlabTile_coord_bounds L.val start' fraction' s' gap L.property.le hFraction' hPitch' j hY 0
  simp only [cuttingSlabAxisOffset, cuttingSlabAxisSpan, ite_true] at hX0 hY0
  have hLow : gap ≤ Y 0 - X 0 := by
    have h := mul_le_mul_of_nonneg_right hOrder L.property.le
    linarith only [h, hX0.2, hY0.1]
  have hXc := cuttingSlabTile_chart_bounds L.val start fraction s gap L.property.le hStart hFraction hFit hPitch i hX 0
  have hYc := cuttingSlabTile_chart_bounds L.val start' fraction' s' gap L.property.le hStart' hFraction' hFit' hPitch' j hY 0
  have hHigh : Y 0 - X 0 ≤ L.val - gap := by linarith only [hYc.2, hXc.1]
  exact (addCircle_dist_ge_of_gap L hLow hHigh).trans
    (coordinateDist_le_torusDistance L (fun d ↦ (X d : AddCircle L.val)) (fun d ↦ (Y d : AddCircle L.val)) 0)

/-- At fixed pitch the number of grid cells has the expected specific
limit, including the prescribed volume fraction of the slab. -/
theorem tendsto_cuttingSlabGrid_card_div_volume {fraction s gap : ℝ}
    (hFraction : 0 ≤ fraction) (hPitch : 0 < s + gap) :
    Tendsto (fun L : ℝ ↦ (Fintype.card (CuttingSlabGrid L fraction s gap) : ℝ) / L ^ 3)
      atTop (𝓝 (fraction / (s + gap) ^ 3)) := by
  let Q (j : Fin 3) := if j = 0 then fraction / (s + gap) else 1 / (s + gap)
  have hD (j : Fin 3) : Tendsto (fun L : ℝ ↦ (cuttingSlabTileCount L fraction s gap j : ℝ) / L)
      atTop (𝓝 (Q j)) := by
    by_cases hj : j = 0
    · simpa only [cuttingSlabTileCount, cuttingSlabAxisSpan, Q, hj, ite_true] using
        tendsto_cuttingTiles_per_side hPitch hFraction
    · simpa only [cuttingSlabTileCount, cuttingSlabAxisSpan, Q, hj, ite_false, one_mul] using
        tendsto_cuttingTiles_per_side hPitch (show 0 ≤ (1 : ℝ) from zero_le_one)
  have h := tendsto_finsetProd Finset.univ (fun j _ ↦ hD j)
  have hF (L : ℝ) : ∏ j : Fin 3, (cuttingSlabTileCount L fraction s gap j : ℝ) / L =
      (Fintype.card (CuttingSlabGrid L fraction s gap) : ℝ) / L ^ 3 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [CuttingSlabGrid, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  have hQ : (∏ j : Fin 3, Q j) = fraction / (s + gap) ^ 3 := by
    rw [Fin.prod_univ_three]
    simp only [Q, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    field_simp [hPitch.ne']
  simpa only [hF, hQ] using h

end
end BoseEinstein

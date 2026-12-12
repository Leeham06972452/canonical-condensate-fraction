import BoseEinstein.IdealAnnulusCellProduct
import BoseEinstein.IdealAnnulusSmoothTrials

/-!
# A thermodynamic packing by separated Dirichlet cells

A regular torus grid leaves room for one cell for each complete group
of particles and one cell for the remainder. The spacing includes the
interaction range on each side of a cell.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The Euclidean centers of a cubic grid on the torus. -/
def dirichletGridCenter (L : SideLength) (m : ℕ) (i : Fin 3 → Fin m) : Fin 3 → ℝ :=
  fun j ↦ ((i j).val + (1 / 2 : ℝ)) * (L.val / m)

/-- One closed cell of side `w` in the physical fundamental cube. -/
def dirichletGridCell (L : SideLength) (m : ℕ) (w : ℝ) (i : Fin 3 → Fin m) : Set (Fin 3 → ℝ) :=
  {x | ∀ j, |x j - dirichletGridCenter L m i j| ≤ w / 2}

theorem dirichletGridCell_coordinate_interior (L : SideLength) {m : ℕ} (hm : 0 < m)
    {w : ℝ} (hgap : w < L.val / m) {i : Fin 3 → Fin m} {x : Fin 3 → ℝ}
    (hx : x ∈ dirichletGridCell L m w i) (j : Fin 3) : 0 < x j ∧ x j < L.val := by
  let d := L.val / (m : ℝ)
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.2 hm)
  have hi₀ : (0 : ℝ) ≤ (i j).val := Nat.cast_nonneg _
  have hi₁ : ((i j).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  have hlo := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ (i j).val + 1 / 2 by linarith) hd.le
  have hhi := mul_le_mul_of_nonneg_right
    (show ((i j).val : ℝ) + 1 / 2 ≤ (m : ℝ) - 1 / 2 by linarith) hd.le
  have hD : (m : ℝ) * d = L.val := by
    dsimp only [d]
    exact mul_div_cancel₀ _ (Nat.cast_pos.2 hm).ne'
  have hX := abs_le.1 (hx j)
  change - (w / 2) ≤ x j - (((i j).val : ℝ) + 1 / 2) * d ∧
    x j - (((i j).val : ℝ) + 1 / 2) * d ≤ w / 2 at hX
  change w < d at hgap
  constructor <;> linarith only [hlo, hhi, hD, hX.1, hX.2, hgap]

private theorem project_dirichletGridCenter (L : SideLength) (m : ℕ) (i : Fin 3 → Fin m) (j : Fin 3) :
    (dirichletGridCenter L m i j : AddCircle L.val) =
      circleGrid L m (i j) + ((L.val / m / 2 : ℝ) : AddCircle L.val) := by
  change (dirichletGridCenter L m i j : AddCircle L.val) =
    ((((i j).val : ℝ) * (L.val / (m : ℝ))) : AddCircle L.val) + ((L.val / m / 2 : ℝ) : AddCircle L.val)
  rw [← AddCircle.coe_add]
  apply congrArg (fun t : ℝ ↦ (t : AddCircle L.val))
  change (((i j).val : ℝ) + 1 / 2) * (L.val / m) = (i j).val * (L.val / m) + L.val / m / 2
  ring

/-- Distinct grid cells keep their positions apart even across the
periodic boundary. -/
theorem dirichletGridCell_separated (L : SideLength) {m : ℕ} (hm : 0 < m)
    {w R : ℝ} (hgap : R + w < L.val / m) {i k : Fin 3 → Fin m} (hik : i ≠ k)
    {x y : Fin 3 → ℝ} (hx : x ∈ dirichletGridCell L m w i) (hy : y ∈ dirichletGridCell L m w k) :
    R < torusDistance L (fun j ↦ (x j : AddCircle L.val)) (fun j ↦ (y j : AddCircle L.val)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hik
  let X (j' : Fin 3) := (x j' : AddCircle L.val)
  let Y (j' : Fin 3) := (y j' : AddCircle L.val)
  let u := (dirichletGridCenter L m i j : AddCircle L.val)
  let v := (dirichletGridCenter L m k j : AddCircle L.val)
  have hc : L.val / m ≤ dist u v := by
    dsimp only [u, v]
    rw [project_dirichletGridCenter, project_dirichletGridCenter, dist_add_right]
    exact circleGrid_distance L hm hj
  have hu : dist (X j) u ≤ w / 2 :=
    (circleDist_project_le L _ _).trans (hx j)
  have hv : dist (Y j) v ≤ w / 2 :=
    (circleDist_project_le L _ _).trans (hy j)
  have hd : R < dist (X j) (Y j) := by
    linarith only [hc, hu, hv, hgap, dist_triangle u (X j) v, dist_triangle (X j) (Y j) v,
      dist_comm u (X j)]
  exact hd.trans_le (coordinateDist_le_torusDistance L X Y j)

private theorem tendsto_floorCells_per_side (ρ : ℝ) {H : ℝ} (hH : 0 < H) :
    Tendsto (fun b : Box ↦ (⌊b.side.val / H⌋₊ : ℝ) / b.side.val)
      (thermodynamic ρ) (𝓝 H⁻¹) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_side_thermodynamic ρ)
  have hlo : Tendsto (fun b : Box ↦ H⁻¹ - b.side.val⁻¹) (thermodynamic ρ) (𝓝 H⁻¹) := by
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := H⁻¹)).sub hi
  apply hlo.squeeze tendsto_const_nhds
  · intro b
    have h₁ := Nat.lt_floor_add_one (b.side.val / H)
    have h₂ : b.side.val / H - 1 ≤ (⌊b.side.val / H⌋₊ : ℝ) := by linarith
    calc
      _ = (b.side.val / H - 1) / b.side.val := by
        field_simp [b.side.property.ne', hH.ne']
      _ ≤ _ := div_le_div_of_nonneg_right h₂ b.side.property.le
  · intro b
    have h₁ := Nat.floor_le (show 0 ≤ b.side.val / H from div_nonneg b.side.property.le hH.le)
    calc
      _ ≤ (b.side.val / H) / b.side.val := div_le_div_of_nonneg_right h₁ b.side.property.le
      _ = _ := by field_simp [b.side.property.ne', hH.ne']

/-- If the number per occupied cell exceeds the density times the grid
spacing cubed, the thermodynamic grid fits all complete cells and one
remainder cell. -/
theorem eventually_grid_fits_canonicalCells {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 0 < n) {H : ℝ} (hH : 0 < H) (hcap : ρ * H ^ 3 < (n : ℝ)) :
    ∀ᶠ b in thermodynamic ρ, ∃ m : ℕ, 0 < m ∧ H ≤ b.side.val / (m : ℝ) ∧
      b.particles / n + 1 ≤ m ^ 3 := by
  let m (b : Box) := ⌊b.side.val / H⌋₊
  let V (b : Box) := (scaledBox hρ b).volume
  have hv : Tendsto V (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox hρ))
  have hN : Tendsto (fun b : Box ↦ ((b.particles / n + 1 : ℕ) : ℝ) / V b)
      (thermodynamic ρ) (𝓝 ((n : ℝ)⁻¹)) := by
    have hi : Tendsto (fun b : Box ↦ (V b)⁻¹) (thermodynamic ρ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hv
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using
      (tendsto_fullCells_per_scaledVolume hρ hn).add hi
  have hmLim : Tendsto (fun b : Box ↦ ((m b ^ 3 : ℕ) : ℝ) / V b)
      (thermodynamic ρ) (𝓝 ((H⁻¹) ^ 3 / ρ)) := by
    refine (((tendsto_floorCells_per_side ρ hH).pow 3).div_const ρ).congr'
      (Eventually.of_forall fun b ↦ ?_)
    change ((m b : ℝ) / b.side.val) ^ 3 / ρ = ((m b ^ 3 : ℕ) : ℝ) / V b
    rw [show V b = b.volume * ρ from scaledBox_volume hρ b, Box.volume, div_pow, Nat.cast_pow, div_div]
  have hlt : (n : ℝ)⁻¹ < (H⁻¹) ^ 3 / ρ := by
    have hp : 0 < ρ * H ^ 3 := mul_pos hρ (pow_pos hH 3)
    rw [show (H⁻¹) ^ 3 / ρ = (ρ * H ^ 3)⁻¹ by field_simp [hρ.ne', hH.ne']]
    simpa only [one_div] using one_div_lt_one_div_of_lt hp hcap
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hlt
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic ρ)) H,
    (tendsto_order.1 hN).2 _ hd₁, (tendsto_order.1 hmLim).1 _ hd₂] with b hL h₁ h₂
  have hm : 0 < m b := Nat.floor_pos.2 ((le_div_iff₀ hH).2 (by simpa only [one_mul] using hL))
  have hstep : H ≤ b.side.val / (m b : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.2 hm)).2
    exact (mul_comm H _).trans_le ((le_div_iff₀ hH).1
      (Nat.floor_le (div_nonneg b.side.property.le hH.le)))
  have hcount : ((b.particles / n + 1 : ℕ) : ℝ) ≤ (m b ^ 3 : ℕ) :=
    (div_le_div_iff_of_pos_right (scaledBox hρ b).volume_pos).1 (h₁.trans h₂).le
  exact ⟨m b, hm, hstep, Nat.cast_le.1 hcount⟩

end
end BoseEinstein

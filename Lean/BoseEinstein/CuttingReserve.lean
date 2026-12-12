import BoseEinstein.ConfinementGrid

/-!
# Integer particle capacity of a reserve box

The reserve takes the exact difference between the target number and
the number assigned to the tiled boxes. Packing the resulting sector in
a separate cube uses the same confinement geometry as the lower trace bound.
-/

namespace BoseEinstein

open Set

noncomputable section

/-- If the tiled density covers the fraction 1−ξ of the desired density
up to small errors, the reserve takes a nonnegative integer remainder
at density at most 2D. -/
theorem exists_reserve_particle_remainder {N M : ℕ} {d D ξ ε V Vreserve : ℝ}
    (hd : 0 < d) (hD : d ≤ D) (hξ : 0 < ξ) (hV : 0 < V)
    (hε : ε ≤ ξ * d / 4) (hReserve : 3 / 4 * ξ * V ≤ Vreserve)
    (hTarget : |(N : ℝ) - d * V| ≤ ε * V)
    (hTiled : |(M : ℝ) - (1 - ξ) * d * V| ≤ ε * V) :
    ∃ J : ℕ, M + J = N ∧ (J : ℝ) ≤ 2 * D * Vreserve := by
  have hT := abs_le.mp hTarget
  have hA := abs_le.mp hTiled
  have hLo : (ξ * d - 2 * ε) * V ≤ (N : ℝ) - M := by nlinarith [hT.1, hA.2]
  have hHi : (N : ℝ) - M ≤ (ξ * d + 2 * ε) * V := by nlinarith [hT.2, hA.1]
  have hM : M ≤ N := Nat.cast_le.mp
    (sub_nonneg.mp ((mul_nonneg (by nlinarith [mul_pos hξ hd]) hV.le).trans hLo))
  refine ⟨N - M, Nat.add_sub_of_le hM, ?_⟩
  rw [Nat.cast_sub hM]
  refine hHi.trans ?_
  calc
    _ ≤ (3 / 2 * ξ * D) * V := by
      apply mul_le_mul_of_nonneg_right _ hV.le
      nlinarith [mul_le_mul_of_nonneg_left hD hξ.le]
    _ = 2 * D * (3 / 4 * ξ * V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hReserve (by linarith)

/-- Number of separated grid cubes available in a reserve volume. -/
theorem exists_reserve_confinement_grid (b : Box) {r D : ℝ} (hr : 0 < r)
    (hS : 6 * r ≤ b.side.val) (hD : 27 * r ^ 3 * D ≤ 1)
    (hN : (b.particles : ℝ) ≤ D * b.volume) :
    ∃ m : ℕ, 0 < m ∧ 2 * r ≤ b.side.val / m ∧ b.particles ≤ m ^ 3 := by
  let m : ℕ := ⌊b.side.val / (2 * r)⌋₊
  have hL : 3 ≤ b.side.val / (2 * r) :=
    (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hFloor := Nat.lt_floor_add_one (b.side.val / (2 * r))
  change b.side.val / (2 * r) < (m : ℝ) + 1 at hFloor
  have hm : 0 < (m : ℝ) := by linarith
  have hstep : 2 * r ≤ b.side.val / m := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * r)).mp
      (Nat.floor_le (div_nonneg b.side.property.le (by positivity)))
  have hCap : b.side.val / (3 * r) ≤ (m : ℝ) := by
    rw [show b.side.val / (3 * r) = (2 / 3) * (b.side.val / (2 * r)) by ring]
    linarith
  have h₁ : (b.particles : ℝ) ≤ (b.side.val / (3 * r)) ^ 3 := by
    refine hN.trans ?_
    rw [div_pow, Box.volume, show (3 * r) ^ 3 = 27 * r ^ 3 by ring]
    apply (le_div_iff₀ (by positivity : 0 < 27 * r ^ 3)).mpr
    calc
      _ = (27 * r ^ 3 * D) * b.side.val ^ 3 := by ring
      _ ≤ 1 * b.side.val ^ 3 := mul_le_mul_of_nonneg_right hD (pow_nonneg b.side.property.le _)
      _ = _ := one_mul _
  have h₂ := h₁.trans (pow_le_pow_left₀ (div_nonneg b.side.property.le (mul_nonneg (by norm_num) hr.le)) hCap 3)
  exact ⟨m, Nat.cast_pos.mp hm, hstep, by exact_mod_cast h₂⟩

/-- Actual allowed interior placements of the remainder in the reserve. -/
theorem exists_reserve_confinement_placement (b : Box) (v : Interaction) {t r D : ℝ}
    (ht : 0 < t) (hr : confinementRange v < r) (hw : confinementWidth t ≤ r)
    (hS : 6 * r ≤ b.side.val) (hD : 27 * r ^ 3 * D ≤ 1)
    (hN : (b.particles : ℝ) ≤ D * b.volume) :
    ∃ c : LiftedConfiguration b, confinementInterior b t c ∧ confinementSeparated b v t c := by
  have hr₀ := (confinementRange_pos v).trans hr
  obtain ⟨m, hm, hstep, hN⟩ := exists_reserve_confinement_grid b hr₀ hS hD hN
  have hcard : Fintype.card (Fin b.particles) ≤ Fintype.card (Fin 3 → Fin m) := by
    simpa only [Fintype.card_fin, Fintype.card_pi_const] using hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let P : ConfinementPlacement b m 1 := (e, fun _ _ ↦ 0)
  have hq : ((1 : ℕ) : ℝ) * confinementWidth t ≤ r := by simpa only [Nat.cast_one, one_mul] using hw
  exact ⟨confinementPlacementCenters b t P,
    confinementPlacementCenters_interior b ht hm hr₀ hstep hq P,
    confinementPlacementCenters_separated b v ht hm hr hstep hq P⟩

end
end BoseEinstein

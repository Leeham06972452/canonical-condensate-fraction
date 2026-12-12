import BoseEinstein.RadialVacancyContinuity

/-!
# Radial vacancy displacement in position coordinates

Away from the center, normalizing the radial directions preserves a
uniform modulus. The radial map clears the inner region while preserving
half of each pair's original excess clearance.
-/

namespace BoseEinstein

open Set
noncomputable section

section RadialMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The outward unit direction at a position relative to the center. -/
def radialUnit (x : H) : H := ‖x‖⁻¹ • x

theorem norm_radialUnit (x : H) (hx : x ≠ 0) : ‖radialUnit x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx
  rw [radialUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

/-- Displace a position outward by the given distance. -/
def radialPush (x : H) (d : ℝ) : H := x + d • radialUnit x

private theorem norm_smul_radialUnit_eq (x : H) (hx : x ≠ 0) : ‖x‖ • radialUnit x = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

theorem radialPush_eq_radial_smul (x : H) (hx : x ≠ 0) (d : ℝ) :
    radialPush x d = (‖x‖ + d) • radialUnit x := by
  rw [radialPush, add_smul, norm_smul_radialUnit_eq x hx]

theorem norm_radialPush (x : H) (hx : x ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    ‖radialPush x d‖ = ‖x‖ + d := by
  rw [radialPush_eq_radial_smul x hx, norm_smul, norm_radialUnit x hx, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) hd), mul_one]

theorem norm_radialPush_sub_self (x : H) (hx : x ≠ 0) (d : ℝ) :
    ‖radialPush x d - x‖ = |d| := by
  rw [radialPush, add_sub_cancel_left, norm_smul, norm_radialUnit x hx, Real.norm_eq_abs, mul_one]

/-- The unit radial directions change at most twice as fast as positions
scaled by the lower bound on distance from the center. -/
theorem norm_radialUnit_sub_le {r : ℝ} (hr : 0 < r) (x y : H) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖radialUnit x - radialUnit y‖ ≤ 2 * ‖x - y‖ / r := by
  have hx' := hr.trans_le hx
  have hy' := hr.trans_le hy
  have hEq : radialUnit x - radialUnit y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    unfold radialUnit
    module
  have hInv : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
    field_simp [hx'.ne', hy'.ne']
  have hA : ‖‖x‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'), div_eq_mul_inv, mul_comm]
  have hB : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, hInv, abs_div, abs_of_pos (mul_pos hx' hy')]
    field_simp [hx'.ne', hy'.ne']
  rw [hEq]
  calc
    _ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = (‖x - y‖ + |‖y‖ - ‖x‖|) / ‖x‖ := by rw [hA, hB, add_div]
    _ ≤ (‖x - y‖ + ‖x - y‖) / ‖x‖ := div_le_div_of_nonneg_right
      (add_le_add_right (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y) _) hx'.le
    _ = 2 * ‖x - y‖ / ‖x‖ := by rw [two_mul]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hr hx

/-- The displacement preserves a uniform path modulus when the radii
stay bounded away from zero. -/
theorem norm_radialPush_sub_le {r : ℝ} (hr : 0 < r) (x y : H) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖)
    (d e : ℝ) (he : 0 ≤ e) :
    ‖radialPush x d - radialPush y e‖ ≤ ‖x - y‖ + |d - e| + e * (2 * ‖x - y‖ / r) := by
  have hEq : radialPush x d - radialPush y e =
      (x - y + (d - e) • radialUnit x) + e • (radialUnit x - radialUnit y) := by
    unfold radialPush
    module
  rw [hEq]
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx)
  have hA : ‖(d - e) • radialUnit x‖ = |d - e| := by
    rw [norm_smul, norm_radialUnit x hx₀, Real.norm_eq_abs, mul_one]
  have hB : ‖e • (radialUnit x - radialUnit y)‖ ≤ e * (2 * ‖x - y‖ / r) := by
    rw [norm_smul, Real.norm_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (norm_radialUnit_sub_le hr x y hx hy) he
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by rw [hA])) hB)

/-- The radial push preserves at least half of a pair's initial excess
distance above the required clearance. -/
theorem norm_sub_radialPush_ge (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) {d e a : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : |d - e| ≤ (‖x - y‖ - a) / 2) :
    (‖x - y‖ + a) / 2 ≤ ‖radialPush x d - radialPush y e‖ := by
  have hGap : |d - e| ≤ (‖‖x‖ • radialUnit x - ‖y‖ • radialUnit y‖ - a) / 2 := by
    rwa [norm_smul_radialUnit_eq x hx, norm_smul_radialUnit_eq y hy]
  have hClear := radial_increase_preserves_clearance (radialUnit x) (radialUnit y)
    (norm_radialUnit x hx) (norm_radialUnit y hy) (norm_nonneg x) (norm_nonneg y) hd he hGap
  rw [norm_smul_radialUnit_eq x hx, norm_smul_radialUnit_eq y hy,
    ← radialPush_eq_radial_smul x hx, ← radialPush_eq_radial_smul y hy] at hClear
  exact hClear

end RadialMap

variable {ι : Type*}

theorem hardSphereRadialIncrease_le (L : SideLength) {a : ℝ} (ha : 0 ≤ a)
    (z : Torus L) (X : ι → Torus L) (i : ι) :
    hardSphereRadialIncrease L a z X i ≤ 3 * a := by
  unfold hardSphereRadialIncrease radialIncrease
  have hOffers : (radialIncreaseOffers (fun j ↦ 3 * a - torusDistance L z (X j))
      (hardSphereRadialCost L a X) i).Nonempty := ⟨0, Or.inl rfl⟩
  refine csSup_le hOffers ?_
  rintro _ (rfl | ⟨n, p, _, rfl⟩)
  · exact mul_nonneg (by norm_num) ha
  · have hc : 0 ≤ clearancePathCost (hardSphereRadialCost L a X) p :=
      Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
    exact (sub_le_self _ hc).trans (sub_le_self _ (Real.sqrt_nonneg _))

set_option maxHeartbeats 800000 in
/-- In a local Euclidean lift, radial vacancy displacement preserves
the path modulus on configurations without a close chain. -/
theorem norm_radialPush_sub_le_of_no_closeChain [Fintype ι] (L : SideLength) {a r δ : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hδ : 0 ≤ δ) (z : Torus L)
    (X Y : ι → Torus L) (m : ℕ)
    (hNoX : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (X (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a X) p ≤ 3 * a → False)
    (hNoY : ∀ p : Fin (m + 1) → ι, Function.Injective p →
      torusDistance L z (Y (p 0)) ≤ 3 * a →
      clearancePathCost (hardSphereRadialCost L a Y) p ≤ 3 * a → False)
    (hMove : ∀ i, torusDistance L (X i) (Y i) ≤ δ) (i : ι)
    (x y : Position) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) (hXY : ‖x - y‖ ≤ δ) :
    ‖radialPush x (hardSphereRadialIncrease L a z X i) - radialPush y (hardSphereRadialIncrease L a z Y i)‖ ≤
      (1 + (m : ℝ) + 6 * a / r) * δ := by
  let d := hardSphereRadialIncrease L a z X i
  let e := hardSphereRadialIncrease L a z Y i
  have he : 0 ≤ e := (hardSphereRadialIncrease_nonneg_and_clear L ha z Y i).1
  have hE : e ≤ 3 * a := hardSphereRadialIncrease_le L ha z Y i
  have hd : |d - e| ≤ (m : ℝ) * δ :=
    abs_hardSphereRadialIncrease_sub_le_of_no_closeChain L ha hδ z X Y m hNoX hNoY hMove i
  calc
    _ ≤ ‖x - y‖ + |d - e| + e * (2 * ‖x - y‖ / r) := norm_radialPush_sub_le hr x y hx hy d e he
    _ ≤ δ + (m : ℝ) * δ + (3 * a) * (2 * δ / r) := add_le_add (add_le_add hXY hd)
      (mul_le_mul hE (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXY (by norm_num)) hr.le)
        (by positivity) (by positivity))
    _ = _ := by ring

end
end BoseEinstein

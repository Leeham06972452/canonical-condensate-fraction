import BoseEinstein.NormalCycles

/-!
# The Euclidean return weight in density units

One cycle returns with weight equal to the physical torus volume times the
three-dimensional Euclidean heat kernel at its total duration.
-/

namespace BoseEinstein

noncomputable section

/-- The weight of a uniformly rooted Euclidean cycle with `k` legs. -/
def euclideanCycleReturnWeight (b : Box) (T : Temperature) (k : ℕ) : ℝ :=
  b.volume * (Real.sqrt (4 * Real.pi * ((2 * k : ℕ) * (T.val⁻¹ / 2))))⁻¹ ^ 3

theorem euclideanCycleReturnWeight_eq_scaledIdeal {ρ : ℝ} (hρ : 0 < ρ)
    (b : Box) (T : Temperature) (n : ℕ) :
    euclideanCycleReturnWeight b T (n + 1) =
      (scaledBox hρ b).volume * idealCycleCoefficient (scaledInverseTemperature ρ T) n := by
  let ℓ := densityLength ρ
  let β := scaledInverseTemperature ρ T
  let x := ((n : ℝ) + 1) * β
  have hℓ : 0 < ℓ := densityLength_pos hρ
  have hβ : 0 < β := scaledInverseTemperature_pos hρ T
  have hx : 0 < x := mul_pos (by positivity) hβ
  have hT := T.property
  have hTime : 4 * Real.pi * ((2 * (n + 1) : ℕ) * (T.val⁻¹ / 2)) = ℓ ^ 2 * x := by
    dsimp only [x, β, scaledInverseTemperature]
    change _ = ℓ ^ 2 * (((n : ℝ) + 1) * (4 * Real.pi / (ℓ ^ 2 * T.val)))
    push_cast
    field_simp [hℓ.ne', hT.ne']
  have hInv : ℓ⁻¹ ^ 3 = ρ := by
    change (densityLength ρ)⁻¹ ^ 3 = ρ
    rw [inv_pow, densityLength_cube hρ, inv_inv]
  have hPower : (Real.sqrt x)⁻¹ ^ 3 = x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    norm_num
  rw [euclideanCycleReturnWeight, hTime, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓ.le,
    mul_inv, mul_pow, hInv, hPower, scaledBox_volume hρ]
  exact (mul_assoc _ _ _).symm

end
end BoseEinstein

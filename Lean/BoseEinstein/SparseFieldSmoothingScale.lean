import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Healing-scale normalization of the sparse-field bound

Multiplying the probe mass by the sum of the Gaussian cell bounds yields
the small overlap coefficient used to absorb the absolute field mass.
-/

namespace BoseEinstein

/-- At `u K² = 1`, the probe factor `r`, the Gaussian factor `K⁻³`,
the overlap `(K/r)^ν` and the excess-energy factor `1/u` multiply to
`(r/K)^(1-ν)`. -/
theorem sparseField_overlap_scale {r K u ν : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hu : 0 < u) (huK : u * K ^ 2 = 1) :
    r * ((K / r) ^ ν / u / K ^ 3) = (r / K) ^ (1 - ν) := by
  have hInv : u⁻¹ = K ^ 2 := by
    rw [← one_div]
    exact (div_eq_iff hu.ne').mpr (by rw [mul_comm, huK])
  have hPow : (r / K) ^ (1 - ν) = (r / K) * (K / r) ^ ν := by
    rw [Real.rpow_sub (div_pos hr hK), Real.rpow_one,
      Real.div_rpow hr.le hK.le, Real.div_rpow hK.le hr.le]
    field_simp [hr.ne', hK.ne', (Real.rpow_pos_of_pos hr ν).ne',
      (Real.rpow_pos_of_pos hK ν).ne']
  rw [hPow, div_eq_mul_inv ((K / r) ^ ν) u, hInv]
  field_simp [hK.ne']

/-- Put the coarse-cell sum into the form used by the negative-field
absorption argument. The constants `C` and `ε` include the prefactors
of the Gaussian and of the probe mass. -/
theorem sparseField_absorption_input {r K u ν C ε n M : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hu : 0 < u) (huK : u * K ^ 2 = 1)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hRaw : M ≤ C * ε * r * (n + (n * K ^ 3 + (K / r) ^ ν * (M + 1) / u) / K ^ 3)) :
    M ≤ (2 * C) * ε * (n * r + (r / K) ^ (1 - ν) * (M + 1)) := by
  have hEnergy :
      C * ε * r * (n + (n * K ^ 3 + (K / r) ^ ν * (M + 1) / u) / K ^ 3) =
        C * ε * (2 * n * r + (r / K) ^ (1 - ν) * (M + 1)) := by
    rw [← sparseField_overlap_scale hr hK hu huK, add_div,
      mul_div_cancel_right₀ n (pow_ne_zero _ hK.ne')]
    ring
  rw [hEnergy] at hRaw
  have hExtra : 0 ≤ C * ε * ((r / K) ^ (1 - ν) * (M + 1)) := by positivity
  nlinarith only [hRaw, hExtra]

end BoseEinstein

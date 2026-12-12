import Mathlib

/-!
# The time tail in the sparse Kato estimate

The spatial shell bound gives the exponent `3 - ν` on the ratio of
the fine scale to the diffusion scale. In time this gives an integrable
power precisely for `ν < 1`.
-/

namespace BoseEinstein.SparseSiteGeometry

open Filter MeasureTheory Set

/-- The tail integral from one diffusion time at the fine scale onward. -/
theorem integral_sparse_diffusion_tail {r ν : ℝ} (hr : 0 < r) (hν : ν < 1) :
    (∫ s in Ioi (r ^ 2), (r / Real.sqrt s) ^ (3 - ν)) = 2 * r ^ 2 / (1 - ν) := by
  let d : ℝ := -(3 - ν) / 2
  have hD : d < -1 := by dsimp [d]; linarith
  have hR : 0 < r ^ 2 := by positivity
  have hFun : (fun s : ℝ ↦ (r / Real.sqrt s) ^ (3 - ν)) =ᵐ[volume.restrict (Ioi (r ^ 2))]
      (fun s ↦ r ^ (3 - ν) * s ^ d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ := hR.trans hs
    rw [Real.div_rpow hr.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs₀.le, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg hs₀.le]
    congr 1
    dsimp [d]
    ring
  rw [integral_congr_ae hFun, integral_const_mul, integral_Ioi_rpow_of_lt hD hR]
  have hPow : (r ^ (2 : ℕ)) ^ (d + 1) = r ^ (ν - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    norm_num [d]
    ring
  rw [hPow, ← mul_div_assoc, mul_neg, ← Real.rpow_add hr]
  rw [show 3 - ν + (ν - 1) = (2 : ℝ) by ring, Real.rpow_two]
  have hdenom : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.ne'
  have hdenom' : d + 1 ≠ 0 := by linarith
  apply (div_eq_div_iff hdenom' hdenom).2
  dsimp [d]
  ring

end BoseEinstein.SparseSiteGeometry

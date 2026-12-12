import BoseEinstein.SparseProbeWarmAlignedBinDrift

/-! The normalized drift on a bounded physical window stays small for
coarse-scale pin separations and arms of quadratic coarse length. -/

namespace BoseEinstein

open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

noncomputable section

/-- A uniform bound on physical pin velocity controls the normalized
drift inside any window of physical duration at most one. -/
theorem sparseProbe_warmNormalizedDrift_le_one {τ H Δ : ℝ}
    (hτ : 0 < τ) (hH : 0 ≤ H) (hΔ : 0 ≤ Δ) (hTime : τ * Δ ≤ 1)
    (hSpeed : H * Real.sqrt (2 * τ) ≤ τ) : H * Real.sqrt Δ ≤ 1 := by
  have hσ : 0 ≤ Real.sqrt (2 * τ) := Real.sqrt_nonneg _
  have hSquare := pow_le_pow_left₀ (mul_nonneg hH hσ) hSpeed 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * τ)] at hSquare
  have hH₂ : H ^ 2 ≤ τ / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_of_mul_le_mul_right _ hτ)
    nlinarith only [hSquare]
  have hBound := mul_le_mul_of_nonneg_right hH₂ hΔ
  apply (sq_le_sq₀ (mul_nonneg hH (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [mul_pow, Real.sq_sqrt hΔ]
  nlinarith only [hBound, hTime]

/-- Bounded pin velocity is enough for a unit bound on the drift
exponent of any microscopic bin. -/
theorem sparseProbe_warmBinDrift_le {τ Δ w : ℝ}
    (hτ : 0 < τ) (hΔ : 0 ≤ Δ) (hTime : τ * Δ ≤ 1) (hSpeed : |w| ≤ τ) :
    Δ * w ^ 2 ≤ (2 * τ) * 1 := by
  have hSquare := pow_le_pow_left₀ (abs_nonneg w) hSpeed 2
  rw [sq_abs] at hSquare
  have hMul := mul_le_mul_of_nonneg_left hSquare hΔ
  have hTime' := mul_le_mul_of_nonneg_left hTime hτ.le
  nlinarith only [hMul, hTime', hτ.le]

/-- Once the healing scale is large at fixed duration ratio, a
coarse-scale pin displacement has arbitrarily small physical velocity. -/
theorem sparseProbe_warmPinSpeed_le_of_coarse {K H τ A a : ℝ}
    (hK : 0 ≤ K) (ha : 0 < a) (hWide : H ≤ A * K)
    (hLength : a * K ^ 2 ≤ τ) (hSmall : 8 * A / a ≤ K) : 8 * H ≤ τ := by
  have hRatio := (div_le_iff₀ ha).mp hSmall
  have hMul := mul_le_mul_of_nonneg_right hRatio hK
  linarith only [mul_le_mul_of_nonneg_left hWide (by norm_num : (0 : ℝ) ≤ 8), hLength,
    show 8 * (A * K) ≤ a * K ^ 2 by nlinarith only [hMul]]

end
end BoseEinstein

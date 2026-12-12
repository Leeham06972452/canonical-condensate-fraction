import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Identifying bounded power-series coefficients from positive arguments
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

private theorem tendsto_boundedPowerSeries_head {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) :
    Tendsto (fun r : ℝ ↦ ∑' n, a n * r ^ n) (𝓝[Set.Ioi 0] 0) (𝓝 (a 0)) := by
  have hSum : Summable (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
  have hPt (n : ℕ) : Tendsto (fun r : ℝ ↦ a n * r ^ n) (𝓝[Set.Ioi 0] 0) (𝓝 (a n * 0 ^ n)) :=
    ((continuous_const.mul (continuous_id.pow n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hBound : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, ∀ n : ℕ, ‖a n * r ^ n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
    have hPos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, 0 < r := self_mem_nhdsWithin
    have hLt : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, r < 1 / 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hPos, hLt] with r hr ht n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hr.le]
    exact mul_le_mul (ha n) (pow_le_pow_left₀ hr.le ht.le n) (pow_nonneg hr.le _) hC
  have h := tendsto_tsum_of_dominated_convergence hSum hPt hBound
  have he : (∑' n : ℕ, a n * 0 ^ n) = a 0 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero]), pow_zero, mul_one]
  rwa [he] at h

private theorem summable_boundedPowerSeries {a : ℕ → ℝ} {C r : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n ↦ a n * r ^ n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hr₁).mul_left C)
  intro n
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr _)

private theorem boundedPowerSeries_head_eq {a b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (h : ∀ r : ℝ, 0 < r → r < 1 → (∑' n, a n * r ^ n) = ∑' n, b n * r ^ n) :
    a 0 = b 0 := by
  have he : (fun r : ℝ ↦ ∑' n, a n * r ^ n) =ᶠ[𝓝[Set.Ioi 0] 0] (fun r ↦ ∑' n, b n * r ^ n) := by
    have hPos : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, 0 < r := self_mem_nhdsWithin
    have hLt : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0, r < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hPos, hLt] with r hr hr₁
    exact h r hr hr₁
  exact tendsto_nhds_unique ((tendsto_boundedPowerSeries_head hC ha).congr' he)
    (tendsto_boundedPowerSeries_head hC hb)

private theorem boundedPowerSeries_shift {a : ℕ → ℝ} {C r : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n, a n * r ^ n) = a 0 + r * (∑' n, a (n + 1) * r ^ n) := by
  have h := summable_boundedPowerSeries ha hr hr₁
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr h), pow_zero, mul_one]
  congr 1
  simp_rw [pow_succ', ← mul_left_comm, tsum_mul_left]

/-- A power series with uniformly bounded real coefficients is
determined by its values at all positive arguments below one. -/
theorem boundedPowerSeries_coefficients_eq {a b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (h : ∀ r : ℝ, 0 < r → r < 1 → (∑' n, a n * r ^ n) = ∑' n, b n * r ^ n) :
    a = b := by
  have hShift (k : ℕ) : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n, a (n + k) * r ^ n) = ∑' n, b (n + k) * r ^ n := by
    induction k with
    | zero => simpa only [Nat.add_zero] using h
    | succ k ih =>
      have ha' (n : ℕ) := ha (n + k)
      have hb' (n : ℕ) := hb (n + k)
      have hHead := boundedPowerSeries_head_eq hC ha' hb' ih
      intro r hr hr₁
      have he := ih r hr hr₁
      rw [boundedPowerSeries_shift ha' hr.le hr₁, boundedPowerSeries_shift hb' hr.le hr₁] at he
      change a (0 + k) + _ = b (0 + k) + _ at he
      rw [show a (0 + k) = b (0 + k) from hHead] at he
      have hTail := mul_left_cancel₀ hr.ne' (add_left_cancel he)
      simpa only [Nat.succ_add, Nat.add_succ, Nat.add_comm 1] using hTail
  funext k
  have he := boundedPowerSeries_head_eq hC (fun n ↦ ha (n + k)) (fun n ↦ hb (n + k)) (hShift k)
  simpa only [Nat.zero_add] using he

end BoseEinstein


import BoseEinstein.SparseFieldWholePeriodReturnCost
import BoseEinstein.SparseFieldSmoothingGaussian
import BoseEinstein.LongProbeShortThermalLimit

/-! Uniform control of the finite short-return series on the healing clock. -/
namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal
open private summable_longProbeUnitCycleWeight from BoseEinstein.LongProbeShortThermalLimit

noncomputable section

private theorem inverse_sqrt_cube_eq_longProbeUnitCycleWeight (n : ℕ) :
    ((Real.sqrt ((n : ℝ) + 1)) ^ 3)⁻¹ = longProbeUnitCycleWeight n := by
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [longProbeUnitCycleWeight, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn,
    Real.rpow_neg hn]
  norm_num

/-- At the whole-period healing cutoff the short-cycle return term is
bounded uniformly in the box, the number of removed legs and the period. -/
theorem exists_wholePeriodShortReturnCost_le_of_healingClock (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : SideLength) (T : Temperature) {K μ : ℝ} {k : ℕ},
      0 < K → 4 * K < L.val → 1 ≤ T.val⁻¹ → (k : ℝ) * T.val⁻¹ ≤ K ^ 2 →
      0 ≤ μ → μ * K ^ 2 ≤ M →
      wholePeriodShortReturnCost L T μ (2 * k) ≤ ENNReal.ofReal B := by
  obtain ⟨H, hH, hKernel⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let D := Real.exp (2 * M) * H
  have hD : 0 ≤ D := mul_nonneg (Real.exp_nonneg _) hH
  have hWeight (n : ℕ) : 0 ≤ longProbeUnitCycleWeight n :=
    Real.rpow_nonneg (by positivity) _
  refine ⟨D * (∑' n, longProbeUnitCycleWeight n),
    mul_nonneg hD (tsum_nonneg hWeight), ?_⟩
  intro L T K μ k hK hSide hβ₁ hk hμ hμK
  unfold wholePeriodShortReturnCost
  calc
    _ ≤ ∑ n ∈ Finset.range (2 * k), ENNReal.ofReal (D * longProbeUnitCycleWeight n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n + 1 ≤ 2 * k := Finset.mem_range.mp hn
      let s : ℝ := ((n + 1 : ℕ) : ℝ) * T.val⁻¹
      have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
      have hs : 0 < s := mul_pos (by positivity) hβ
      have hsK : s ≤ 2 * K ^ 2 := calc
        _ ≤ ((2 * k : ℕ) : ℝ) * T.val⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hβ.le
        _ = 2 * ((k : ℝ) * T.val⁻¹) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (by norm_num)
      have hSL : s ≤ L.val ^ 2 := hsK.trans (by nlinarith only [hK, hSide, sq_nonneg (L.val - 4 * K)])
      have hNX : (n : ℝ) + 1 ≤ s := by
        dsimp only [s]
        push_cast
        exact le_mul_of_one_le_right (by positivity) hβ₁
      have hCharge : μ * ((n + 1 : ℕ) : ℝ) / T.val ≤ 2 * M := by
        calc
          _ = μ * s := by simp only [s, div_eq_mul_inv, mul_assoc]
          _ ≤ μ * (2 * K ^ 2) := mul_le_mul_of_nonneg_left hsK hμ
          _ ≤ _ := by linarith only [hμK, show μ * (2 * K ^ 2) = 2 * (μ * K ^ 2) by ring]
      have hZero : torusDistance L 0 0 = 0 := by simp [torusDistance]
      have hFree := hKernel L hs hSL 0 0
      rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at hFree
      have hTherm : H / (Real.sqrt s) ^ 3 ≤ H * longProbeUnitCycleWeight n := by
        rw [← inverse_sqrt_cube_eq_longProbeUnitCycleWeight, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hH (pow_pos (Real.sqrt_pos.2 (by positivity)) _)
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hNX) 3)
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hCharge))
        (hFree.trans (ENNReal.ofReal_le_ofReal hTherm))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      dsimp only [D]
      ring
    _ = ENNReal.ofReal (∑ n ∈ Finset.range (2 * k), D * longProbeUnitCycleWeight n) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun n _ ↦ mul_nonneg hD (hWeight n)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (summable_longProbeUnitCycleWeight.sum_le_tsum _ (fun n _ ↦ hWeight n)) hD

end
end BoseEinstein

import BoseEinstein.RescaledIdealHeatSeries

/-!
# Uniform finite-box estimates for the massive ideal reference
-/

namespace BoseEinstein

noncomputable section

/-- Infinite-volume thermal density with positive mass. -/
def massiveIdealContinuumDensity (β m : ℝ) : ℝ :=
  ∑' n, massiveCycleWeight β m n * rescaledCycleTime β n ^ (-(3 / 2 : ℝ))

/-- At zero mass the heat series gives the ideal critical density in the
rescaled units. -/
theorem massiveIdealContinuumDensity_zero {β : ℝ} (hβ : 0 < β) :
    massiveIdealContinuumDensity β 0 = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  calc
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * β ^ (-(3 / 2 : ℝ)) := by
      unfold massiveIdealContinuumDensity
      refine tsum_congr (fun n ↦ ?_)
      simp only [massiveCycleWeight, mul_zero, Real.exp_zero, one_mul, rescaledCycleTime,
        Real.mul_rpow (show 0 ≤ (n : ℝ) + 1 by positivity) hβ.le]
    _ = _ := tsum_mul_right

theorem massiveIdealContinuumLogPressure_eq_heatSeries {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    massiveIdealContinuumLogPressure β m =
      ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * massiveCycleWeight β m n * rescaledCycleTime β n ^ (-(3 / 2 : ℝ)) := by
  rw [(massiveIdealContinuumLogPressure_series hβ hm).2, ← tsum_mul_left]
  apply tsum_congr
  intro n
  let x := (n : ℝ) + 1
  have hx : 0 < x := by dsimp only [x]; positivity
  have hPow : x⁻¹ * x ^ (-(3 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
    norm_num
  change β ^ (-(3 / 2 : ℝ)) * (Real.exp (-x * (β * m)) * x ^ (-(5 / 2 : ℝ))) =
    x⁻¹ * Real.exp (-(x * β) * m) * (x * β) ^ (-(3 / 2 : ℝ))
  rw [Real.mul_rpow hx.le hβ.le, ← hPow, show -(x * β) * m = -x * (β * m) by ring]
  ring

private theorem weightedHeatSeries_volume_bounds (L : SideLength) {β m Q : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hw₁ : ∀ n, w n ≤ 1)
    (hQ : HasSum (fun n ↦ w n * massiveCycleWeight β m n) Q) :
    let ideal := ∑' n, w n * massiveCycleWeight β m n * rescaledCycleTime β n ^ (-(3 / 2 : ℝ))
    let box := ∑' n, w n * massiveCycleWeight β m n * rescaledHeatTraceDensity L (rescaledCycleTime β n)
    ideal ≤ box ∧ box ≤ ideal + (52 / L.val ^ 3) * Q := by
  let F (n : ℕ) := w n * massiveCycleWeight β m n
  let f (n : ℕ) := rescaledCycleTime β n ^ (-(3 / 2 : ℝ))
  let g (n : ℕ) := rescaledHeatTraceDensity L (rescaledCycleTime β n)
  let C := 52 / L.val ^ 3
  have hF (n) : 0 ≤ F n := mul_nonneg (hw n) (Real.exp_nonneg _)
  have hLo (n) : f n ≤ g n := idealHeatDensity_le_rescaledHeatTraceDensity L (rescaledCycleTime_pos hβ n)
  have hHi (n) : g n ≤ f n + C := by
    have h : g n - f n ≤ C := rescaledHeatTraceDensity_sub_le_inv_volume L (rescaledCycleTime_pos hβ n)
    linarith only [h]
  have hS : Summable (fun n ↦ F n * g n) := summable_weighted_rescaledHeatSeries L hβ hm w hw hw₁
  have hS' : Summable (fun n ↦ F n * f n) := hS.of_nonneg_of_le
    (fun n ↦ mul_nonneg (hF n) (Real.rpow_nonneg (rescaledCycleTime_pos hβ n).le _))
    (fun n ↦ mul_le_mul_of_nonneg_left (hLo n) (hF n))
  change (∑' n, F n * f n) ≤ (∑' n, F n * g n) ∧ _ ≤ (∑' n, F n * f n) + C * Q
  refine ⟨hS'.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hLo n) (hF n)) hS, ?_⟩
  refine hasSum_le (fun n ↦ ?_) hS.hasSum (hS'.hasSum.add (hQ.mul_left C))
  exact (mul_le_mul_of_nonneg_left (hHi n) (hF n)).trans_eq (by ring)

private theorem hasSum_massiveCycleWeight_boseOccupation {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    HasSum (massiveCycleWeight β m) (boseOccupation (β * m)) := by
  let z := Real.exp (-(β * m))
  have h₀ : 0 ≤ z := Real.exp_nonneg _
  have h₁ : z < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ hm))
  have hG : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z / (1 - z)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one h₀ h₁).mul_left z
  have hz : z / (1 - z) = boseOccupation (β * m) := by
    simpa only [idealGeometricSuccess, sub_sub_cancel, z] using idealGeometricSuccess_mean (mul_pos hβ hm).le
  rw [hz] at hG
  exact hG.congr_fun (massiveCycleWeight_eq_pow β m)

private theorem hasSum_massiveCycleWeight_log {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * massiveCycleWeight β m n) (idealLogWeight (β * m)) := by
  have hZ : |Real.exp (-(β * m))| < 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ hm))
  refine (Real.hasSum_pow_div_log_of_abs_lt_one hZ).congr_fun (fun n ↦ ?_)
  rw [massiveCycleWeight_eq_pow, div_eq_mul_inv, mul_comm]

/-- The finite-size correction to the logarithmic pressure is nonnegative
and bounded by the zero-mode logarithm times a constant over the volume. -/
theorem massiveIdealLogPartition_div_volume_bounds (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealContinuumLogPressure β m ≤ massiveIdealLogPartition L β m / L.val ^ 3 ∧
    massiveIdealLogPartition L β m / L.val ^ 3 ≤
      massiveIdealContinuumLogPressure β m + (52 / L.val ^ 3) * idealLogWeight (β * m) := by
  rw [massiveIdealLogPartition_div_volume_eq_heatSeries L hβ hm, massiveIdealContinuumLogPressure_eq_heatSeries hβ hm.le]
  exact weightedHeatSeries_volume_bounds L hβ hm (fun n ↦ ((n : ℝ) + 1)⁻¹)
    (fun _ ↦ inv_nonneg.2 (by positivity))
    (fun n ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (hasSum_massiveCycleWeight_log hβ hm)

/-- The finite-size correction to the thermal density is bounded by
the zero-mode mean times the inverse volume. -/
theorem massiveIdealBoxDensity_bounds (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealContinuumDensity β m ≤ massiveIdealBoxDensity L β m ∧
    massiveIdealBoxDensity L β m ≤ massiveIdealContinuumDensity β m + (52 / L.val ^ 3) * boseOccupation (β * m) := by
  rw [massiveIdealBoxDensity_eq_heatSeries L hβ hm]
  unfold massiveIdealContinuumDensity
  have h := weightedHeatSeries_volume_bounds L hβ hm (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    ((hasSum_massiveCycleWeight_boseOccupation hβ hm).congr_fun (fun _ ↦ one_mul _))
  simpa only [one_mul] using h

theorem boseOccupation_le_inv_gap {a : ℝ} (ha : 0 < a) :
    boseOccupation a ≤ a⁻¹ :=
  inv_anti₀ ha (by linarith only [Real.add_one_le_exp a])

theorem idealLogWeight_le_log_one_add_inv_gap {a : ℝ} (ha : 0 < a) :
    idealLogWeight a ≤ Real.log (1 + a⁻¹) := by
  have hExp := Real.add_one_le_exp a
  have hE : 0 < 1 + a := by positivity
  have hz : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hE).2 (by linarith)
  have hR : a / (1 + a) ≤ 1 - Real.exp (-a) :=
    (show a / (1 + a) = 1 - (1 + a)⁻¹ by field_simp; ring).le.trans (sub_le_sub_left hz _)
  have hL := Real.log_le_log (div_pos ha hE) hR
  unfold idealLogWeight
  have hinv : (a / (1 + a))⁻¹ = 1 + a⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  rw [← hinv, Real.log_inv]
  exact neg_le_neg hL

end
end BoseEinstein

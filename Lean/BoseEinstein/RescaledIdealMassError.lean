import BoseEinstein.RescaledIdealThermalBounds

/-!
# Small-mass error in the thermal density
-/

namespace BoseEinstein

noncomputable section

private theorem one_sub_exp_neg_le_quarter_power {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ≤ x ^ (1 / 4 : ℝ) := by
  by_cases h : x ≤ 1
  · have hExp : 1 - Real.exp (-x) ≤ x := by linarith only [Real.add_one_le_exp (-x)]
    have hPow := Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hPow
    exact hExp.trans hPow
  · exact (sub_le_self _ (Real.exp_nonneg _)).trans
      (Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) (by norm_num))

private theorem summable_rescaledCycleTime_rpow {β s : ℝ} (hβ : 0 < β) (hs : s < -1) :
    Summable (fun n ↦ rescaledCycleTime β n ^ s) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hs)
  refine (h.mul_right (β ^ s)).congr (fun n ↦ ?_)
  rw [rescaledCycleTime, Real.mul_rpow (show 0 ≤ (n : ℝ) + 1 by positivity) hβ.le]

set_option maxHeartbeats 1100000 in
/-- Positive mass decreases the continuum ideal density. A quarter-power
bound suffices uniformly for the healing-length boxes. -/
theorem exists_massiveIdealContinuumDensity_mass_bound :
    ∃ C > (0 : ℝ), ∀ {β m : ℝ}, 0 < β → 0 < m →
      0 ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - massiveIdealContinuumDensity β m ∧
      zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - massiveIdealContinuumDensity β m ≤
        C * β ^ (-(5 / 4 : ℝ)) * m ^ (1 / 4 : ℝ) := by
  let S := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))
  have hS₀ : 0 ≤ S := tsum_nonneg (fun n ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨S + 1, by linarith, fun {β m} hβ hm ↦ ?_⟩
  let f (n : ℕ) := rescaledCycleTime β n ^ (-(3 / 2 : ℝ))
  let g (n : ℕ) := massiveCycleWeight β m n * f n
  let h (n : ℕ) := rescaledCycleTime β n ^ (-(5 / 4 : ℝ)) * m ^ (1 / 4 : ℝ)
  have hfs : Summable f := summable_rescaledCycleTime_rpow hβ (by norm_num)
  have hhs : Summable h := (summable_rescaledCycleTime_rpow hβ (by norm_num : -(5 / 4 : ℝ) < -1)).mul_right _
  have hfn (n) : 0 ≤ f n := Real.rpow_nonneg (rescaledCycleTime_pos hβ n).le _
  have hgf (n) : g n ≤ f n := mul_le_of_le_one_left (hfn n)
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (rescaledCycleTime_pos hβ n).le) hm.le))
  have hgs : Summable g := hfs.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.exp_nonneg _) (hfn n)) hgf
  have hTerm (n) : f n - g n ≤ h n := by
    let t := rescaledCycleTime β n
    have ht : 0 < t := rescaledCycleTime_pos hβ n
    change t ^ (-(3 / 2 : ℝ)) - massiveCycleWeight β m n * t ^ (-(3 / 2 : ℝ)) ≤ _
    have hW : massiveCycleWeight β m n = Real.exp (-(t * m)) := by
      unfold massiveCycleWeight
      rw [neg_mul]
    rw [hW, ← one_sub_mul]
    refine (mul_le_mul_of_nonneg_right (one_sub_exp_neg_le_quarter_power (mul_pos ht hm)) (hfn n)).trans_eq ?_
    change (t * m) ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)) = t ^ (-(5 / 4 : ℝ)) * m ^ (1 / 4 : ℝ)
    rw [Real.mul_rpow ht.le hm.le,
      show t ^ (1 / 4 : ℝ) * m ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)) =
        (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ))) * m ^ (1 / 4 : ℝ) by ring, ← Real.rpow_add ht]
    norm_num
  have hMassless : (∑' n, f n) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
    rw [← massiveIdealContinuumDensity_zero hβ]
    unfold massiveIdealContinuumDensity
    simp only [massiveCycleWeight, mul_zero, Real.exp_zero, one_mul, f]
  have hCorr : (∑' n, h n) = S * β ^ (-(5 / 4 : ℝ)) * m ^ (1 / 4 : ℝ) := by
    dsimp only [h]
    rw [tsum_mul_right]
    calc
      _ = (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * β ^ (-(5 / 4 : ℝ))) * m ^ (1 / 4 : ℝ) := by
        congr 1
        refine tsum_congr (fun n ↦ ?_)
        exact Real.mul_rpow (by positivity : 0 ≤ (n : ℝ) + 1) hβ.le
      _ = _ := by rw [tsum_mul_right]
  change 0 ≤ _ - (∑' n, g n) ∧ _ - (∑' n, g n) ≤ _
  rw [← hMassless]
  refine ⟨sub_nonneg.2 (hgs.tsum_le_tsum hgf hfs), ?_⟩
  have hBound := (hfs.sub hgs).tsum_le_tsum hTerm hhs
  rw [hfs.tsum_sub hgs, hCorr] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hβ.le _))
    (Real.rpow_nonneg hm.le _))

/-- The difference between the finite massive pressure and the massless
pressure is bounded by a bulk mass error and a finite-volume term. -/
theorem massiveIdealBoxPressure_abs_le (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    |(massiveIdealLogPartition L β m / L.val ^ 3) / β - idealContinuumLogPressure β / β| ≤
      m * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) +
        (52 / L.val ^ 3) * Real.log (1 + (β * m)⁻¹) / β := by
  obtain ⟨hL, hR⟩ := massiveIdealLogPartition_div_volume_bounds L hβ hm
  have hMass := idealContinuumLogPressure_sub_massive_le hβ hm.le
  have hZero := massiveIdealContinuumLogPressure_le hβ hm.le
  have hLog := mul_le_mul_of_nonneg_left (idealLogWeight_le_log_one_add_inv_gap (mul_pos hβ hm))
    (show 0 ≤ 52 / L.val ^ 3 from div_nonneg (by norm_num) (pow_nonneg L.property.le _))
  have hFinite₀ : 0 ≤ (52 / L.val ^ 3) * Real.log (1 + (β * m)⁻¹) :=
    mul_nonneg (div_nonneg (by norm_num) (pow_nonneg L.property.le _))
      (Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.2 (mul_nonneg hβ.le hm.le))))
  have hBulk₀ : 0 ≤ β * m * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) :=
    mul_nonneg (mul_nonneg hβ.le hm.le) (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _))
  have hTotal : |massiveIdealLogPartition L β m / L.val ^ 3 - idealContinuumLogPressure β| ≤
      β * m * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) +
        (52 / L.val ^ 3) * Real.log (1 + (β * m)⁻¹) := abs_le.2
    ⟨by linarith only [hMass, hL, hFinite₀], by linarith only [hR, hZero, hLog, hBulk₀]⟩
  rw [← sub_div, abs_div, abs_of_pos hβ]
  refine (div_le_div_of_nonneg_right hTotal hβ.le).trans_eq ?_
  rw [add_div]
  congr 1
  field_simp [hβ.ne']

end
end BoseEinstein

import BoseEinstein.RescaledIdealThermalBounds

/-!
# Scalar pressure comparisons for momentum-dependent gaps
-/

namespace BoseEinstein

noncomputable section

/-- The total logarithmic partition function of an ideal dispersion. -/
def idealDispersionLogPartition (gap : Mode → ℝ) : ℝ :=
  ∑' k, idealLogWeight (gap k)

theorem summable_idealDispersionLogPartition {gap : Mode → ℝ}
    (hS : Summable (fun k ↦ Real.exp (-gap k))) :
    Summable (fun k ↦ idealLogWeight (gap k)) := by
  simpa only [idealLogWeight, sub_eq_add_neg] using (Real.summable_log_one_add_of_summable hS.neg).neg

theorem massiveIdealLogPartition_eq_dispersion (L : SideLength) (β m : ℝ) :
    massiveIdealLogPartition L β m = idealDispersionLogPartition (idealModeGap L β m) := by
  simp only [massiveIdealLogPartition, idealDispersionLogPartition, idealLogWeight, massiveIdealModeWeight, tsum_neg]

/-- A gap decrease costs at most the decrease times the new mode mean. -/
theorem idealLogWeight_gap_difference_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ idealLogWeight a - idealLogWeight b ∧
      idealLogWeight a - idealLogWeight b ≤ (b - a) * boseOccupation a := by
  have hq (x : ℝ) (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have hb := ha.trans_le hab
  have hMono : 1 - Real.exp (-a) ≤ 1 - Real.exp (-b) :=
    sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg hab)) _
  have hRatio := Real.log_le_sub_one_of_pos (div_pos (hq b hb) (hq a ha))
  have hSub : (1 - Real.exp (-b)) / (1 - Real.exp (-a)) - 1 =
      (Real.exp (-a) - Real.exp (-b)) / (1 - Real.exp (-a)) := by
    field_simp [(hq a ha).ne']
    ring
  rw [Real.log_div (hq b hb).ne' (hq a ha).ne', hSub] at hRatio
  have hGap : Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) := by
    have hExp := Real.add_one_le_exp (-(b - a))
    rw [show Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) by rw [← Real.exp_add]; congr 1; ring]
    nlinarith only [mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg (-a))]
  have hMean : Real.exp (-a) / (1 - Real.exp (-a)) = boseOccupation a := by
    simpa only [idealGeometricSuccess, sub_sub_cancel] using idealGeometricSuccess_mean ha.le
  refine ⟨?_, ?_⟩
  · unfold idealLogWeight
    linarith only [Real.log_le_log (hq a ha) hMono]
  · have hBound : idealLogWeight a - idealLogWeight b ≤
        (Real.exp (-a) - Real.exp (-b)) / (1 - Real.exp (-a)) := by
      unfold idealLogWeight
      linarith only [hRatio]
    refine hBound.trans ?_
    exact (div_le_div_of_nonneg_right hGap (hq a ha).le).trans_eq (by rw [mul_div_assoc, hMean])

theorem idealLogWeight_le_two_exp_neg {a : ℝ} (h : Real.exp (-a) ≤ 1 / 2) :
    idealLogWeight a ≤ 2 * Real.exp (-a) := by
  let z := Real.exp (-a)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have h₁ : 0 < 1 - z := by dsimp only [z] at *; linarith
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.2 h₁)
  rw [Real.log_inv] at hLog
  change -Real.log (1 - z) ≤ 2 * z
  have heq : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [h₁.ne']; ring
  refine hLog.trans (heq.le.trans ((div_le_iff₀ h₁).2 ?_))
  have hz' : z ≤ 1 / 2 := h
  nlinarith only [mul_le_mul_of_nonneg_left hz' hz]

/-- A Bose occupation admits an exponential envelope for moment bounds. -/
theorem boseOccupation_le_two_exp_neg_half_div {a : ℝ} (ha : 0 < a) :
    boseOccupation a ≤ 2 * Real.exp (-(a / 2)) / a := by
  have hA : 0 < a / 2 := half_pos ha
  have hD : (a / 2) * Real.exp (a / 2) ≤ Real.exp a - 1 := by
    calc
      _ ≤ (Real.exp (a / 2) - 1) * Real.exp (a / 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (a / 2)]) (Real.exp_nonneg _)
      _ = Real.exp a - Real.exp (a / 2) := by
        rw [sub_mul, one_mul, ← Real.exp_add, add_halves]
      _ ≤ _ := sub_le_sub_left (Real.one_le_exp hA.le) _
  unfold boseOccupation
  refine (inv_anti₀ (mul_pos hA (Real.exp_pos _)) hD).trans_eq ?_
  rw [Real.exp_neg]
  field_simp [ha.ne', (Real.exp_ne_zero _)]

end
end BoseEinstein

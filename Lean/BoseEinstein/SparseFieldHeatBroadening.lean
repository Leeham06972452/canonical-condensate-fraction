import BoseEinstein.CanonicalCloseProbeThinBridge

/-! A uniform comparison of the free heat kernel across a fixed healing-scale displacement. -/
namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Displacing a heat-kernel endpoint by at most a fixed multiple of the healing
length costs a constant when the kernel time is broadened by a factor of four. -/
theorem exists_sparseField_freeHeat_broadened (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {t K : ℝ}, 0 < K → K ^ 2 / 4 ≤ t →
      t ≤ L.val ^ 2 → ∀ x z w : Torus L,
      torusDistance L z w ≤ R * K →
      freeTorusHeatKernel L t x z ≤ ENNReal.ofReal A * freeTorusHeatKernel L (4 * t) x w := by
  obtain ⟨C, hC, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let B := C * (Real.sqrt (16 * Real.pi)) ^ 3
  let A := B * Real.exp (R ^ 2 / 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := mul_nonneg hB (Real.exp_nonneg _)
  refine ⟨A, hA, ?_⟩
  intro L t K hK htK htSide x z w hNear
  have ht : 0 < t := (by positivity : 0 < K ^ 2 / 4).trans_le htK
  have ht' : 0 < 4 * t := by positivity
  let dx := torusDistance L x z
  let dw := torusDistance L x w
  let D := ((Real.sqrt (4 * Real.pi * (4 * t)))⁻¹) ^ 3
  have hD : 0 < D := by dsimp only [D]; positivity
  have hCD : C / (Real.sqrt t) ^ 3 = B * D := by
    dsimp only [D, B]
    rw [show 4 * Real.pi * (4 * t) = (16 * Real.pi) * t by ring, Real.sqrt_mul (by positivity : 0 ≤ 16 * Real.pi)]
    rw [mul_inv, mul_pow, inv_pow]
    have hP : Real.sqrt (16 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hP]
  obtain ⟨lift, _, hLift, hLo⟩ := exists_deletionArmDirectGaussian_lift_le L (4 * t) x w
  have hLow : ENNReal.ofReal (D * Real.exp (-dw ^ 2 / (16 * t))) ≤ freeTorusHeatKernel L (4 * t) x w := by
    rw [deletionArmDirectGaussian_eq ht', hLift, show 4 * (4 * t) = 16 * t by ring] at hLo
    exact hLo
  have hTri : dw ≤ dx + R * K := (torusDistance_triangle L x z w).trans (add_le_add_right hNear dx)
  have hSq : dw ^ 2 ≤ 2 * dx ^ 2 + 2 * (R * K) ^ 2 := by
    have hw : 0 ≤ dw := Real.sqrt_nonneg _
    have h := pow_le_pow_left₀ hw hTri 2
    nlinarith only [h, sq_nonneg (dx - R * K)]
  have hRBound : (R * K) ^ 2 / (8 * t) ≤ R ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * t)).2
    have h := mul_le_mul_of_nonneg_left htK (sq_nonneg R)
    convert (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)) using 1 <;> ring
  have hExp : -dx ^ 2 / (8 * t) ≤ R ^ 2 / 2 + -dw ^ 2 / (16 * t) := by
    have hFirst : -dx ^ 2 / (8 * t) ≤ (R * K) ^ 2 / (8 * t) + -dw ^ 2 / (16 * t) := by
      field_simp [ht.ne']
      nlinarith only [hSq]
    exact hFirst.trans (add_le_add hRBound le_rfl)
  refine (hGaussian L ht htSide x z).trans
    ((ENNReal.ofReal_le_ofReal (q := A * (D * Real.exp (-dw ^ 2 / (16 * t)))) ?_).trans ?_)
  · change (C / (Real.sqrt t) ^ 3) * Real.exp (-dx ^ 2 / (8 * t)) ≤
      A * (D * Real.exp (-dw ^ 2 / (16 * t)))
    rw [hCD]
    calc
      _ ≤ (B * D) * Real.exp (R ^ 2 / 2 + -dw ^ 2 / (16 * t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (mul_nonneg hB hD.le)
      _ = _ := by rw [Real.exp_add]; dsimp only [A]; ring
  · rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul' le_rfl hLow

end
end BoseEinstein

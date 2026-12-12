import BoseEinstein.IdealHighMomentumPressure
import BoseEinstein.IdealHigherMomentumMoments

/-!
# High-momentum pressure error at the logarithmic cutoff
-/

namespace BoseEinstein

noncomputable section

set_option maxHeartbeats 950000 in
/-- The logarithmic cutoff makes the high-momentum pressure change
quadratic in the dilute parameter, uniformly in positive mass. -/
theorem exists_logCutoff_highMomentum_pressure_bound {β₀ ε : ℝ}
    (hβ₀ : 0 < β₀) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {u β m : ℝ},
      1 ≤ L.val → 0 < u → u ≤ u₀ → β₀ ≤ β → 0 < m →
      idealDispersionLogPartition (reducedHighModeGap L β m ε (-Real.log u)) -
        massiveIdealLogPartition L β m ≤ C * u ^ 2 * L.val ^ 3 := by
  let a := β₀ * ε * rescaledKineticCoefficient / 2
  have ha : 0 < a := div_pos (mul_pos (mul_pos hβ₀ hε) rescaledKineticCoefficient_pos) (by norm_num)
  let T : Temperature := ⟨a⁻¹, inv_pos.2 ha⟩
  let B := (1 + Real.sqrt T.val / (2 * Real.sqrt Real.pi)) ^ 3
  have hB : 0 < B := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))) _
  let u₀ := Real.exp (-(1 + 2 / a))
  refine ⟨2 * B, mul_pos (by norm_num) hB, u₀, Real.exp_pos _, fun L {u β m} hL hu hu₀ hβ hm ↦ ?_⟩
  let P := -Real.log u
  have hP : 1 + 2 / a ≤ P := by
    have h := Real.log_le_log hu hu₀
    rw [show u₀ = Real.exp (-(1 + 2 / a)) from rfl, Real.log_exp] at h
    dsimp only [P]
    linarith only [h]
  have hP₁ : 1 ≤ P := by linarith only [hP, div_pos (by norm_num : (0 : ℝ) < 2) ha]
  have hA : 2 ≤ a * P := (div_le_iff₀ ha).1 (by linarith only [hP]) |>.trans_eq (mul_comm _ _)
  have hA₂ : 2 * P ≤ a * P ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hA (zero_le_one.trans hP₁)
    nlinarith only [h]
  have hCut : 1 ≤ β₀ * ε * rescaledKineticCoefficient * P ^ 2 := by
    rw [show β₀ * ε * rescaledKineticCoefficient = 2 * a by dsimp only [a]; ring]
    nlinarith only [hA₂, hP₁]
  have hExp : Real.exp (-a * P ^ 2) ≤ u ^ 2 := by
    calc
      _ ≤ Real.exp (-(2 * P)) := Real.exp_le_exp.2 (by linarith only [hA₂])
      _ = _ := by
        change Real.exp (-(2 * -Real.log u)) = _
        rw [show -(2 * -Real.log u) = Real.log u + Real.log u by ring, Real.exp_add, Real.exp_log hu, pow_two]
  have h := (reducedHighModeGap_logPartition_sub_le L hβ₀ hβ hm hε hε₁ (zero_le_one.trans hP₁) hCut).2
  have hTrace : oneParticleHeatTrace L T ≤ B * L.val ^ 3 :=
    oneParticleHeatTrace_le_volume_mul_thermalFactor L T hL
  refine h.trans ?_
  calc
    _ ≤ (2 * u ^ 2) * (B * L.val ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp (by norm_num)) hTrace
        (oneParticleHeatTrace_pos L T).le (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = _ := by ring

end
end BoseEinstein

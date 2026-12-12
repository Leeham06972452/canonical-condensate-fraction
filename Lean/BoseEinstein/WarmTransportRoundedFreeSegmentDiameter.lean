import BoseEinstein.WarmTransportFreeSegmentDiameter
import BoseEinstein.OpenArmWholePeriodCanonicalRoundedWarmMean

/-! The integrated segment diameter tail at the physical warm scales. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set Filter OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The actual odd whole-period duration and the terminal trim give
exponential decay in the inverse square root of the duration multiplier. -/
theorem exists_lintegral_roundedWarmMarkPinnedChainMass_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) {t₀ r : ℝ}, 0 < t₀ → 0 < r →
        scaledInverseTemperature ρ T ≤ t₀ * r ^ 2 →
        ∀ (L : SideLength) {A : Set (Torus L)}, MeasurableSet A → ∀ (α : Icc (0 : ℝ) 1),
        let k := ⌊t₀ * r ^ 2 / scaledInverseTemperature ρ T⌋₊
        let R := t₀ ^ (1 / 4 : ℝ) * r / 2
        let τ := densityDilationTemperature hρ T
        (∫⁻ e, wholePeriodMarkPinnedChainMass L τ k A R α e ∂EndpointVolume ⟨1, L⟩) ≤
          (unitInterval.toNNReal α : ℝ≥0∞) * (volume : Measure (Torus L)) A *
            (C * ENNReal.ofReal (Real.exp (-c / Real.sqrt t₀))) := by
  obtain ⟨c, C, hc, hC, hBound⟩ := exists_lintegral_wholePeriodMarkPinnedChainMass_le
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro ρ hρ T t₀ r ht₀ hr hβ L A hA α k R τ
  have hDur : wholePeriodSegmentDuration τ k ≤ t₀ * r ^ 2 := by
    have hArm := (densityDilation_roundedWarmArmDuration_bounds hρ T ht₀ hβ).2
    change WholePeriodBath.armDuration τ.val⁻¹ k ≤ 3 * t₀ / (8 * Real.pi) * r ^ 2 at hArm
    have hEq : wholePeriodSegmentDuration τ k = 2 * WholePeriodBath.armDuration τ.val⁻¹ k := by
      unfold wholePeriodSegmentDuration WholePeriodBath.armDuration
      ring
    have hFactor : 2 * (3 * t₀ / (8 * Real.pi)) ≤ t₀ := by
      have hSide : 3 * t₀ ≤ 4 * Real.pi * t₀ :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three] : (3 : ℝ) ≤ 4 * Real.pi) ht₀.le
      have hRatio : 3 * t₀ / (4 * Real.pi) ≤ t₀ :=
        (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm t₀] using hSide)
      convert hRatio using 1
      ring
    rw [hEq]
    calc
      _ ≤ 2 * (3 * t₀ / (8 * Real.pi) * r ^ 2) := mul_le_mul_of_nonneg_left hArm (by norm_num)
      _ = (2 * (3 * t₀ / (8 * Real.pi))) * r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (sq_nonneg _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine (hBound L τ k hA hR α).trans ?_
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  apply (div_le_iff₀ (wholePeriodSegmentDuration_pos τ k)).mpr
  have hSquare : (t₀ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt t₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀.le, Real.sqrt_eq_rpow]
    norm_num
  have hRoot : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀
  calc
    -c * R ^ 2 = (-(c / 4) / Real.sqrt t₀) * (t₀ * r ^ 2) := by
      dsimp only [R]
      rw [div_pow, mul_pow, hSquare]
      let s := Real.sqrt t₀
      have hs : s ^ 2 = t₀ := Real.sq_sqrt ht₀.le
      change -c * (s * r ^ 2 / 2 ^ 2) = -(c / 4) / s * (t₀ * r ^ 2)
      rw [← hs]
      have hs₀ : s ≠ 0 := hRoot.ne'
      field_simp [hs₀]; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hDur
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hRoot.le)

end
end BoseEinstein.MarkedSegment

import BoseEinstein.BelowCriticalColdSubperiod
import BoseEinstein.SparseProbeBoundedColdQuarterContactAbsorb

/-! The dilute healing clock meets the small centered-contact hypotheses. -/

namespace BoseEinstein

open Filter Set OAI.HardSphere
open scoped Topology

noncomputable section

/-- At a fixed native healing fraction, the dilated scattering length
is the microscopic contact scale and the two-cut probe still has a
positive exterior duration. The range-to-scattering ratio is fixed. -/
theorem eventually_sparseProbeBoundedColdQuarter_nativeContactClock
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    {fraction arm duration reach chart rStay : ℝ}
    (hFraction : 0 < fraction) (hArm : fraction ≤ arm) (hDuration : 0 < duration)
    (hReach : 0 < reach) (hChart : 0 < chart) (hStay : rStay < 1)
    (hPeriod : ∀ᶠ i in atTop,
      4 * fraction ≤ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
        (densityDilationTemperature (hρ i) (T i)).val⁻¹) :
    ∀ᶠ i in atTop,
    let a' := a.canonicalDilation (densityDilationScale (hρ i))
      (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
    let u := ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength
    let K := densityDilationHealingLength (.bounded a) (hρ i)
    let β := (densityDilationTemperature (hρ i) (T i)).val⁻¹
    let t := fraction * K ^ 2
    let l := β / 2 - t
    let R := reach * K
    let H := chart * R
    let R₀ := a.range / (Interaction.bounded a).scatteringLength
    0 < u ∧ u ≤ 1 / 2 ∧ u ^ 2 ≤ duration / 2 ∧ duration ≤ t ∧ 8 * u ^ 2 ≤ t ∧ u * t ≤ arm ∧
      1 ≤ H ∧ 3 * H ≤ t ∧ 1 ≤ β ∧ 0 < l ∧ l + t = β / 2 ∧ a'.range = R₀ * u ∧ rStay + a'.range ≤ 1 := by
  let v := Interaction.bounded a
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let β (i : ℕ) := (densityDilationTemperature (hρ i) (T i)).val⁻¹
  let R₀ := a.range / v.scatteringLength
  have hu₀ : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simp only [u, Interaction.scatteringLength_densityDilation]
    simpa only [zero_mul, Function.comp_apply] using h.mul_const v.scatteringLength
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hRange (i : ℕ) : confinementRange (v.densityDilation (hρ i)) = R₀ * u i := by
    dsimp only [R₀, u]
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    change densityDilationScale (hρ i) * a.range = _
    field_simp [v.scatteringLength_pos.ne']
  have hSmallRange := (tendsto_order.1 (show Tendsto (fun i ↦ R₀ * u i) atTop (𝓝 0) by
    simpa only [mul_zero] using hu₀.const_mul R₀)).2 (1 - rStay) (sub_pos.mpr hStay)
  have hKsq : Tendsto (fun i ↦ fraction * (K i) ^ 2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hFraction).2 ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hK)
  have hH : Tendsto (fun i ↦ chart * (reach * K i)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hChart).2 ((tendsto_const_mul_atTop_of_pos hReach).2 hK)
  have huSq : Tendsto (fun i ↦ u i ^ 2) atTop (𝓝 0) := by simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hu₀.pow 2
  filter_upwards [hPeriod, (tendsto_order.1 hu₀).2 (1 / 2) (by norm_num),
    (tendsto_order.1 huSq).2 (duration / 2) (half_pos hDuration),
    hKsq.eventually_ge_atTop (max duration 2), hH.eventually_ge_atTop 1,
    hK.eventually_ge_atTop (3 * chart * reach / fraction), hSmallRange] with i hPer hHalf hSquare hT hHC hSlope hShrink
  let t := fraction * K i ^ 2
  let H := chart * (reach * K i)
  have hu : 0 < u i := (v.densityDilation (hρ i)).scatteringLength_pos
  have hKi : 0 < K i := inv_pos.mpr (Real.sqrt_pos.2 hu)
  have hExact : u i * K i ^ 2 = 1 := by
    change u i * (Real.sqrt (u i))⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hExact' : u i * t = fraction := by
    change u i * (fraction * K i ^ 2) = _
    rw [mul_left_comm, hExact, mul_one]
  have hFour : 4 * t ≤ β i := by
    apply (mul_le_mul_iff_right₀ hu).mp
    calc
      u i * (4 * t) = 4 * (u i * t) := by ring
      _ ≤ u i * β i := by rw [hExact']; exact hPer
  have hT₂ : 2 ≤ t := (le_max_right _ _).trans hT
  have hWidth : 3 * H ≤ t := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hFraction).mp hSlope) hKi.le
    change 3 * (chart * (reach * K i)) ≤ fraction * K i ^ 2
    nlinarith only [h]
  have hT₈ : 8 * u i ^ 2 ≤ t := by
    have h := pow_le_pow_left₀ hu.le hHalf.le 2
    nlinarith only [h, hT₂]
  have hRange' : (a.canonicalDilation (densityDilationScale (hρ i))
      (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))).range = R₀ * u i := hRange i
  refine ⟨hu, hHalf.le, hSquare.le, (le_max_left _ _).trans hT, hT₈, hExact'.trans_le hArm, hHC, hWidth,
    by linarith only [hT₂, hFour], by linarith only [hT₂, hFour], sub_add_cancel _ _, hRange', ?_⟩
  rw [hRange']
  linarith only [hShrink]

end
end BoseEinstein

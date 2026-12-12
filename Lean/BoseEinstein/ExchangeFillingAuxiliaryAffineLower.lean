import BoseEinstein.CanonicalHighDensitySupportingLine
import BoseEinstein.RescaledIdealHealingLength

/-! # Affine coercivity on finite auxiliary tori -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology
open private exists_densityDilation_countProfile from BoseEinstein.CanonicalPhysicalCountTail

noncomputable section

set_option maxHeartbeats 1800000 in
/-- At healing scale the actual canonical sector free energy has any
prescribed positive scattering-scale slope at high density. The affine
lower bound holds simultaneously on all admissible sectors. -/
theorem exists_eventually_auxiliary_canonicalAffineLower
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (L : ι → SideLength) (hL : Tendsto (fun i ↦ (L i).val) l atTop)
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβlow : ∀ᶠ i in l, β₀ ≤ β i) (A : ℝ) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) : Temperature := ⟨(β i * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos (hβ i) rescaledKineticCoefficient_pos)⟩
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    (∀ᶠ i in l, u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val) →
    ∃ C > 0, ∀ᶠ i in l, ∀ n : ℕ, let b : Box := ⟨n, L i⟩
      0 < interactionPartitionFunction b (w i) (τ i) →
      (A * b.density - C) * u i ≤ rescaledKineticCoefficient * canonicalSpecificFreeEnergy b (w i) (τ i) +
        idealContinuumLogPressure (β i) / β i := by
  intro w τ u hHeal
  let δ (i : ι) := ρ i ^ (1 / 3 : ℝ)
  let a := v.scatteringLength
  have ha : 0 < a := v.scatteringLength_pos
  have hδ (i : ι) : 0 < δ i := Real.rpow_pos_of_pos (hρ i) _
  have hu (i : ι) : 0 < u i := mul_pos (hδ i) ha
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [δ, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  have hu₀ : Tendsto u l (𝓝 0) := by simpa only [zero_mul] using hδ₀.mul_const a
  obtain ⟨f, M, R, hf, hf₀, hM, hR, hPos, hProfile⟩ := exists_densityDilation_countProfile v
  obtain ⟨k, C, δ₀, hk, hC, hδ₀', hAffine⟩ :=
    exists_highDensity_canonicalFreeEnergy_bound f hf hf₀ hM hR hPos hβ₀
  obtain ⟨P, hP, hPressure⟩ := exists_massiveIdeal_healingLength_standardMass_bounds hβ₀
  let q := (|A| + 1) * a
  have hq : 0 < q := mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) ha
  let x := min 1 (k / q)
  have hx : 0 < x := lt_min one_pos (div_pos hk hq)
  have hx₁ : x ≤ 1 := min_le_left _ _
  have hxq : x * q ≤ k := (le_div_iff₀ hq).1 (min_le_right _ _)
  have hx₃ : x ^ 3 ≤ x := by
    calc
      x ^ 3 = x ^ 2 * x := by ring
      _ ≤ 1 ^ 2 * x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx₁ 2) hx.le
      _ = x := by norm_num
  have hSlope : (A + 1) * a ≤ k / x ^ 3 := calc
    _ ≤ q := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self A) le_rfl) ha.le
    _ ≤ _ := (le_div_iff₀ (pow_pos hx 3)).2 (by rw [mul_comm q]; exact
      (mul_le_mul_of_nonneg_right hx₃ hq.le).trans hxq)
  have hSupport : ∀ᶠ i in l, δ i * R < x / 2 := by
    have h := hδ₀.mul_const R
    rw [zero_mul] at h
    exact h.eventually_lt_const (half_pos hx)
  refine ⟨C / (a * x ^ 6) + P, by positivity, ?_⟩
  filter_upwards [hβlow, hHeal, hu₀.eventually_lt_const one_pos, hδ₀.eventually_lt_const hδ₀',
    hδ₀.eventually_lt_const (sq_pos_of_pos hx), hSupport,
    hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (14 * x)] with i hβi hHi hui hδi hxi hRi hLi hLx
  intro n b hZ
  let m := (u i) ^ (5 / 4 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos (hu i) _
  have hm₁ : m ≤ u i := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (hu i) hui.le (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hBound := hAffine b (w i) hβi hLi hx hx₁ hLx (hδ i) hδi.le hxi.le hRi.le hm (hProfile (hρ i)) hZ
  have h := div_le_div_of_nonneg_right hBound b.volume_pos.le
  have hNorm : (k * (δ i / x ^ 3) - m) * b.density - C * (δ i / x ^ 6) ≤
      rescaledKineticCoefficient * canonicalSpecificFreeEnergy b (w i) (τ i) +
        (massiveIdealLogPartition (L i) (β i) m / (L i).val ^ 3) / β i := by
    rw [sub_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ b.volume_pos.ne'] at h
    simpa only [b, τ, Box.density, Box.volume, canonicalSpecificFreeEnergy, ← mul_div_assoc, div_right_comm] using h
  have hP' := (le_abs_self _).trans (hPressure (L i) (hu i) hui.le hβi hHi).1
  change (massiveIdealLogPartition (L i) (β i) m / (L i).val ^ 3) / β i -
    idealContinuumLogPressure (β i) / β i ≤ _ at hP'
  have huPow : (u i) ^ (19 / 16 : ℝ) ≤ u i := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (hu i) hui.le (by norm_num : (1 : ℝ) ≤ 19 / 16)
  have hP'' := hP'.trans (mul_le_mul_of_nonneg_left huPow hP.le)
  have hDensity : 0 ≤ b.density := div_nonneg (Nat.cast_nonneg _) b.volume_pos.le
  have hGain : (A + 1) * u i * b.density ≤ (k * (δ i / x ^ 3)) * b.density := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSlope (hδ i).le) hDensity
    convert h using 1 <;> dsimp only [u, δ, a] <;> ring
  have hLoss := mul_le_mul_of_nonneg_right hm₁ hDensity
  have hI : C * (δ i / x ^ 6) = (C / (a * x ^ 6)) * u i := by
    change _ = _ * (δ i * a)
    field_simp [ha.ne', hx.ne']
  rw [hI] at hNorm
  change (A * b.density - (C / (a * x ^ 6) + P)) * u i ≤ _
  nlinarith only [hNorm, hGain, hLoss, hP'']

end
end BoseEinstein

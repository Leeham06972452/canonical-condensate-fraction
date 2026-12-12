import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Stability of the scattering energy under a wave replacement

A pointwise bound on the difference of two waves over the support of a
nonnegative potential controls the loss in the weighted energy.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

private theorem one_sub_mul_sqNorm_le_after_replacement {E : Type*} [NormedAddCommGroup E]
    (u w : E) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (1 - ε) * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + ((1 - ε) / ε) * ‖u - w‖ ^ 2 := by
  let a := ‖u‖
  let b := ‖u - w‖
  have hT : ‖w‖ ≤ a + b := by
    calc
      ‖w‖ = ‖u + (w - u)‖ := by rw [add_comm u (w - u), sub_add_cancel]
      _ ≤ ‖u‖ + ‖w - u‖ := norm_add_le _ _
      _ = a + b := by rw [norm_sub_rev]
  have hOne : 0 ≤ 1 - ε := sub_nonneg.2 hε.2.le
  calc
    _ ≤ (1 - ε) * (a + b) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hT 2) hOne
    _ ≤ a ^ 2 + ((1 - ε) / ε) * b ^ 2 := by
      apply (mul_le_mul_iff_of_pos_left hε.1).1
      calc
        _ ≤ ε * a ^ 2 + (1 - ε) * b ^ 2 := by
          nlinarith only [sq_nonneg (ε * a - (1 - ε) * b)]
        _ = _ := by
          rw [mul_add, ← mul_assoc, mul_comm ε ((1 - ε) / ε), div_mul_cancel₀ _ hε.1.ne']

/-- Potential energy is stable under changing the wave by at most
`δ` on the support of the potential. -/
theorem integral_weighted_sqNorm_ge_after_replacement {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {V : Ω → ℝ} {ψ w : Ω → E} {ε δ : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hPos : 0 ≤ᵐ[μ] V) (hV : Integrable V μ)
    (hψ : Integrable (fun x ↦ V x * ‖ψ x‖ ^ 2) μ)
    (hw : Integrable (fun x ↦ V x * ‖w x‖ ^ 2) μ)
    (hNear : ∀ᵐ x ∂μ, V x ≠ 0 → ‖ψ x - w x‖ ≤ δ) :
    (1 - ε) * (∫ x, V x * ‖w x‖ ^ 2 ∂μ) - ((1 - ε) / ε) * δ ^ 2 * (∫ x, V x ∂μ) ≤
      ∫ x, V x * ‖ψ x‖ ^ 2 ∂μ := by
  let C := (1 - ε) / ε
  have hC : 0 ≤ C := div_nonneg (sub_nonneg.2 hε.2.le) hε.1.le
  have hErr : Integrable (fun x ↦ (C * δ ^ 2) * V x) μ := hV.const_mul _
  have hPoint : ∀ᵐ x ∂μ, (1 - ε) * (V x * ‖w x‖ ^ 2) ≤
      V x * ‖ψ x‖ ^ 2 + (C * δ ^ 2) * V x := by
    filter_upwards [hPos, hNear] with x hx hNear'
    by_cases hz : V x = 0
    · simp only [hz, zero_mul, mul_zero, add_zero, le_refl]
    · have hDist := pow_le_pow_left₀ (norm_nonneg _) (hNear' hz) 2
      have h := one_sub_mul_sqNorm_le_after_replacement (ψ x) (w x) hε
      calc
        _ = V x * ((1 - ε) * ‖w x‖ ^ 2) := by ring
        _ ≤ V x * (‖ψ x‖ ^ 2 + C * ‖ψ x - w x‖ ^ 2) := mul_le_mul_of_nonneg_left h hx
        _ ≤ V x * (‖ψ x‖ ^ 2 + C * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDist hC)) hx
        _ = _ := by ring
  have h := integral_mono_ae (hw.const_mul (1 - ε)) (hψ.add hErr) hPoint
  rw [integral_const_mul] at h
  change (1 - ε) * (∫ x, V x * ‖w x‖ ^ 2 ∂μ) ≤
    ∫ x, V x * ‖ψ x‖ ^ 2 + (C * δ ^ 2) * V x ∂μ at h
  rw [integral_add hψ hErr, integral_const_mul] at h
  exact sub_le_iff_le_add.2 h

/-- A lower bound on the unperturbed slice energy survives replacement
in its potential term. The kinetic term is held fixed. -/
theorem scatteringSliceEnergy_ge_after_potential_replacement {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {K V : Ω → ℝ} {ψ w : Ω → E} {ε δ L : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hPos : 0 ≤ᵐ[μ] V)
    (hK : Integrable K μ) (hV : Integrable V μ)
    (hψ : Integrable (fun x ↦ V x * ‖ψ x‖ ^ 2) μ)
    (hw : Integrable (fun x ↦ V x * ‖w x‖ ^ 2) μ)
    (hNear : ∀ᵐ x ∂μ, V x ≠ 0 → ‖ψ x - w x‖ ≤ δ)
    (hLower : L ≤ ∫ x, K x + V x * ‖w x‖ ^ 2 ∂μ) :
    (1 - ε) * L - ((1 - ε) / ε) * δ ^ 2 * (∫ x, V x ∂μ) ≤
      ∫ x, (1 - ε) * K x + V x * ‖ψ x‖ ^ 2 ∂μ := by
  have h := integral_weighted_sqNorm_ge_after_replacement hε hPos hV hψ hw hNear
  have hL := mul_le_mul_of_nonneg_left hLower (sub_nonneg.2 hε.2.le)
  rw [integral_add hK hw, mul_add] at hL
  rw [integral_add (hK.const_mul (1 - ε)) hψ, integral_const_mul]
  linarith only [h, hL]

/-- Stability after both replacements in the local scattering estimate.
The two errors are weighted by the total potential and the scattering
coefficient respectively. -/
theorem scatteringSliceEnergy_ge_after_wave_and_average_replacement {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {K V : Ω → ℝ} {ψ w : Ω → E} {ε δ₁ δ₂ a : ℝ}
    {Aψ Aw : E} (hε : ε ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hPos : 0 ≤ᵐ[μ] V)
    (hK : Integrable K μ) (hV : Integrable V μ)
    (hψ : Integrable (fun x ↦ V x * ‖ψ x‖ ^ 2) μ)
    (hw : Integrable (fun x ↦ V x * ‖w x‖ ^ 2) μ)
    (hNear : ∀ᵐ x ∂μ, V x ≠ 0 → ‖ψ x - w x‖ ≤ δ₁)
    (hAverage : ‖Aw - Aψ‖ ≤ δ₂)
    (hLower : a * ‖Aw‖ ^ 2 ≤ ∫ x, K x + V x * ‖w x‖ ^ 2 ∂μ) :
    (1 - ε) ^ 2 * a * ‖Aψ‖ ^ 2 -
      ((1 - ε) / ε) * (δ₁ ^ 2 * (∫ x, V x ∂μ) + (1 - ε) * a * δ₂ ^ 2) ≤
        ∫ x, (1 - ε) * K x + V x * ‖ψ x‖ ^ 2 ∂μ := by
  let C := (1 - ε) / ε
  have hOne : 0 ≤ 1 - ε := sub_nonneg.2 hε.2.le
  have hC : 0 ≤ C := div_nonneg hOne hε.1.le
  have hScaled : 0 ≤ (1 - ε) * a := mul_nonneg hOne ha
  have hAvg : (1 - ε) * ‖Aψ‖ ^ 2 ≤ ‖Aw‖ ^ 2 + C * δ₂ ^ 2 :=
    (one_sub_mul_sqNorm_le_after_replacement Aw Aψ hε).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAverage 2) hC))
  have hSlice := scatteringSliceEnergy_ge_after_potential_replacement hε hPos hK hV hψ hw hNear hLower
  let Err := C * (δ₁ ^ 2 * (∫ x, V x ∂μ) + (1 - ε) * a * δ₂ ^ 2)
  change (1 - ε) ^ 2 * a * ‖Aψ‖ ^ 2 - Err ≤ _
  calc
    _ = ((1 - ε) * a) * ((1 - ε) * ‖Aψ‖ ^ 2) - Err := by ring
    _ ≤ ((1 - ε) * a) * (‖Aw‖ ^ 2 + C * δ₂ ^ 2) - Err :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hAvg hScaled) _
    _ = (1 - ε) * (a * ‖Aw‖ ^ 2) - C * δ₁ ^ 2 * (∫ x, V x ∂μ) := by
      dsimp only [Err]
      ring
    _ ≤ _ := hSlice

end
end BoseEinstein

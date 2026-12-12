import BoseEinstein.ColdCutPreparationInputEnergy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Change of density for the normalized half-heat columns -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalize a preparation column, taking the zero column to zero. -/
def coldCutNormalizeColumn (u : H) : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u

private theorem norm_coldCutNormalizeColumn_le (u : H) : ‖coldCutNormalizeColumn u‖ ≤ 1 := by
  rw [coldCutNormalizeColumn, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · rw [inv_mul_cancel₀ hu]

private theorem inner_real_smul_smul_re (V : H →L[ℂ] H) (u : H) (c : ℝ) :
    (⟪(c : ℂ) • u, V ((c : ℂ) • u)⟫_ℂ).re = c ^ 2 * (⟪u, V u⟫_ℂ).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_two, Complex.re_ofReal_mul]

private theorem norm_sq_mul_coldCutNormalizeColumn (V : H →L[ℂ] H) (u : H) :
    ‖u‖ ^ 2 * (⟪coldCutNormalizeColumn u, V (coldCutNormalizeColumn u)⟫_ℂ).re =
      (⟪u, V u⟫_ℂ).re := by
  by_cases hu : u = 0
  · simp [hu]
  rw [coldCutNormalizeColumn, inner_real_smul_smul_re, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_pow, one_mul]

private theorem integrable_column_observable (μ : Measure X) (φ : X → H)
    (hφ : AEStronglyMeasurable φ μ) (hSq : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    (V : H →L[ℂ] H) : Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) μ := by
  have hM := Complex.reCLM.continuous.comp_aestronglyMeasurable
    (hφ.inner (V.continuous.comp_aestronglyMeasurable hφ))
  apply (hSq.const_mul ‖V‖).mono' hM
  apply Eventually.of_forall
  intro x
  change ‖(⟪φ x, V (φ x)⟫_ℂ).re‖ ≤ ‖V‖ * ‖φ x‖ ^ 2
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)))

set_option maxHeartbeats 1800000 in
/-- The tilted and original scalar cut densities prepare the same normalized columns. Their
bounded-observable traces are exactly the unnormalized traces of the tilted and original columns,
respectively, divided by their masses. -/
theorem coldCut_normalizedColumn_trace_changeOfDensity (μ : Measure X) (φ : X → H)
    (hφ : AEStronglyMeasurable φ μ) (hSq : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    (S : X → ℝ) (hS : Measurable S) (t : ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hTiltSq : Integrable (fun x ↦ ‖(Real.exp (t * S x / 2) : ℂ) • φ x‖ ^ 2) μ) :
    let ρ := μ.withDensity (fun x ↦ ENNReal.ofReal (‖φ x‖ ^ 2 / Z))
    let Z' := staticFieldPartitionRatio ρ S t
    let ν := staticFieldTiltedLaw ρ S t
    0 < Z' →
    ∃ Φ : X → H, AEStronglyMeasurable Φ ν ∧ (∀ᵐ x ∂ν, ‖Φ x‖ ≤ 1) ∧
      ∀ V : H →L[ℂ] H,
        Integrable (fun x ↦ (⟪Φ x, V (Φ x)⟫_ℂ).re) ν ∧
        (∫ x, (⟪Φ x, V (Φ x)⟫_ℂ).re ∂ν) =
          (∫ x, (⟪(Real.exp (t * S x / 2) : ℂ) • φ x, V ((Real.exp (t * S x / 2) : ℂ) • φ x)⟫_ℂ).re ∂μ) /
            (Z * Z') ∧
        Integrable (fun x ↦ (Z' * Real.exp (-(t * S x))) * (⟪Φ x, V (Φ x)⟫_ℂ).re) ν ∧
        (∫ x, (Z' * Real.exp (-(t * S x))) * (⟪Φ x, V (Φ x)⟫_ℂ).re ∂ν) =
          (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) / Z := by
  intro ρ Z' ν hZ'
  let Φ (x : X) := coldCutNormalizeColumn (φ x)
  let c (x : X) := Real.exp (t * S x / 2)
  let u (x : X) := (c x : ℂ) • φ x
  let d₀ (x : X) := ENNReal.ofReal (‖φ x‖ ^ 2 / Z)
  let d₁ (x : X) := ENNReal.ofReal (Real.exp (t * S x) * ‖φ x‖ ^ 2 / (Z * Z'))
  have hd₀ : AEMeasurable d₀ μ := (((hφ.norm.pow 2).aemeasurable.div_const _).ennreal_ofReal)
  have hd₁ : AEMeasurable d₁ μ := ((((hS.const_mul t).exp.aemeasurable.mul
    (hφ.norm.pow 2).aemeasurable).div_const _).ennreal_ofReal)
  have hNu : ν = μ.withDensity d₁ := by
    change (μ.withDensity d₀).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (t * S x) / Z')) = _
    rw [← withDensity_mul₀ hd₀ (((hS.const_mul t).exp.div_const _).ennreal_ofReal).aemeasurable]
    refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change ENNReal.ofReal (‖φ x‖ ^ 2 / Z) * ENNReal.ofReal (Real.exp (t * S x) / Z') = d₁ x
    rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hZ.le)]
    congr 1
    ring
  have hF : AEStronglyMeasurable Φ μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.norm.aemeasurable.inv.aestronglyMeasurable).smul hφ
  have hU : AEStronglyMeasurable u μ :=
    ((Complex.continuous_ofReal.measurable.comp (((hS.const_mul t).div_const 2).exp)).aestronglyMeasurable).smul hφ
  have hAc : ν ≪ μ := hNu ▸ withDensity_absolutelyContinuous μ d₁
  refine ⟨Φ, hF.mono_ac hAc, Eventually.of_forall fun x ↦ norm_coldCutNormalizeColumn_le (φ x), ?_⟩
  intro V
  let P (x : X) := (⟪Φ x, V (Φ x)⟫_ℂ).re
  let Q (x : X) := Z' * Real.exp (-(t * S x)) * P x
  let p (x : X) := (⟪u x, V (u x)⟫_ℂ).re
  let q (x : X) := (⟪φ x, V (φ x)⟫_ℂ).re
  have hPi : Integrable (fun x ↦ p x / (Z * Z')) μ := (integrable_column_observable μ u hU hTiltSq V).div_const _
  have hQi : Integrable (fun x ↦ q x / Z) μ := (integrable_column_observable μ φ hφ hSq V).div_const _
  have hEqP (x : X) : (d₁ x).toReal • P x = p x / (Z * Z') := by
    change (ENNReal.ofReal (Real.exp (t * S x) * ‖φ x‖ ^ 2 / (Z * Z'))).toReal * P x = _
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (mul_nonneg hZ.le hZ'.le))]
    have hc : c x ^ 2 = Real.exp (t * S x) := by
      rw [show c x = Real.exp (t * S x / 2) from rfl, pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [show p x = c x ^ 2 * q x from inner_real_smul_smul_re V (φ x) (c x), hc,
      div_mul_eq_mul_div, mul_assoc, norm_sq_mul_coldCutNormalizeColumn V (φ x)]
  have hEqQ (x : X) : (d₁ x).toReal • Q x = q x / Z := by
    change (ENNReal.ofReal (Real.exp (t * S x) * ‖φ x‖ ^ 2 / (Z * Z'))).toReal * Q x = _
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (mul_nonneg hZ.le hZ'.le))]
    change Real.exp (t * S x) * ‖φ x‖ ^ 2 / (Z * Z') * (Z' * Real.exp (-(t * S x)) * P x) = _
    rw [Real.exp_neg]
    have hExp := (Real.exp_pos (t * S x)).ne'
    calc
      _ = (‖φ x‖ ^ 2 * P x) / Z := by field_simp [hZ.ne', hZ'.ne', hExp]
      _ = _ := by rw [norm_sq_mul_coldCutNormalizeColumn V (φ x)]
  have hFin : ∀ᵐ x ∂μ, d₁ x < ∞ := Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  change Integrable P ν ∧ (∫ x, P x ∂ν) = (∫ x, p x ∂μ) / (Z * Z') ∧
    Integrable Q ν ∧ (∫ x, Q x ∂ν) = (∫ x, q x ∂μ) / Z
  rw [hNu, integrable_withDensity_iff_integrable_smul₀' hd₁ hFin,
    integrable_withDensity_iff_integrable_smul₀' hd₁ hFin,
    integral_withDensity_eq_integral_toReal_smul₀ hd₁ hFin,
    integral_withDensity_eq_integral_toReal_smul₀ hd₁ hFin]
  simp_rw [hEqP, hEqQ, integral_div]
  exact ⟨hPi, trivial, hQi, trivial⟩

end
end BoseEinstein

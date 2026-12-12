import BoseEinstein.RootPartialInnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The fixed-sector shell observable

A shell test can depend on the partner coordinate and on the isolation mask
in the remaining coordinates. The resulting operator is a sum of positive
operators, one for each ordered distinguished particle and partner.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Integrate against a complex row of the shell kernel in the distinguished coordinate. -/
def shellFibreAmplitude (w : X × Y → ℂ) (f : X × Y → ℂ) (y : Y) : ℂ :=
  ∫ x, conj (w (x, y)) * f (x, y) ∂μ

omit [IsFiniteMeasure ν] in
theorem measurable_shellFibreAmplitude {w f : X × Y → ℂ}
    (hw : Measurable w) (hf : Measurable f) :
    Measurable (shellFibreAmplitude (μ := μ) w f) :=
  ((continuous_star.measurable.comp hw).mul hf).stronglyMeasurable.integral_prod_left'.measurable

theorem ae_shellFibre {p : X × Y → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae h)

variable (w : X × Y → ℂ) (hw : Measurable w) (C : ℝ≥0)
  (hC : ∀ y, (∫⁻ x, ‖w (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)

include hw hC in
private theorem shellFibreAmplitude_sq_bound (f : Lp ℂ 2 (μ.prod ν)) :
    (∫⁻ y, ‖shellFibreAmplitude (μ := μ) w f y‖ₑ ^ 2 ∂ν) ≤
      (C : ℝ≥0∞) ^ 2 * ENNReal.ofReal (‖f‖ ^ 2) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  calc
    _ ≤ ∫⁻ y, (C : ℝ≥0∞) ^ 2 * (∫⁻ x, ‖f (x, y)‖ₑ ^ 2 ∂μ) ∂ν := by
      apply lintegral_mono
      intro y
      exact (enorm_integral_conj_mul_sq_le μ (hw.comp measurable_prodMk_right)
        (hf.comp measurable_prodMk_right)).trans (mul_le_mul' (hC y) le_rfl)
    _ = _ := by
      have hf₂ := hf.enorm.pow_const (2 : ℕ)
      rw [lintegral_const_mul _ (hf₂.lintegral_prod_left' (μ := μ)), ← lintegral_prod_symm' _ hf₂,
        lintegral_sq_enorm_Lp_eq]

include hw hC in
private theorem memLp_shellFibreAmplitude (f : Lp ℂ 2 (μ.prod ν)) :
    MemLp (shellFibreAmplitude (μ := μ) w f) 2 ν := by
  have hMeas := (measurable_shellFibreAmplitude (μ := μ) hw
    (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable (μ := ν)
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hMeas).mpr ?_
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hTwo]
  simpa only [ENNReal.rpow_two] using
    (shellFibreAmplitude_sq_bound w hw C hC f).trans_lt (by finiteness)

include hw hC in
private theorem integrable_shellFibreIntegrand (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ conj (w (x, y)) * f (x, y)) μ := by
  have hW : ∀ y, MemLp (fun x ↦ conj (w (x, y))) 2 μ := by
    intro y
    have hm := ((continuous_star.measurable.comp hw).comp
      (measurable_prodMk_right : Measurable (fun x : X ↦ (x, y)))).aestronglyMeasurable (μ := μ)
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).mpr ?_
    have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hTwo]
    have hconj (x : X) : ‖conj (w (x, y))‖ₑ = ‖w (x, y)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    change (∫⁻ x, ‖conj (w (x, y))‖ₑ ^ (2 : ℝ) ∂μ) < ∞
    simpa only [ENNReal.rpow_two, Function.comp_apply, hconj] using
      (hC y).trans_lt (by finiteness)
  have hMeas := (Lp.stronglyMeasurable f).measurable
  have hMeas₂ := hMeas.enorm.pow_const (2 : ℕ)
  have hInt : (∫⁻ y, ∫⁻ x, ‖f (x, y)‖ₑ ^ 2 ∂μ ∂ν) ≠ ∞ := by
    rw [← lintegral_prod_symm' _ hMeas₂, lintegral_sq_enorm_Lp_eq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (hMeas₂.lintegral_prod_left' (μ := μ)) hInt] with y hy
  have hm := (hMeas.comp (measurable_prodMk_right :
    Measurable (fun x : X ↦ (x, y)))).aestronglyMeasurable (μ := μ)
  have hF : MemLp (fun x ↦ f (x, y)) 2 μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).mpr ?_
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Function.comp_apply] using hy
  exact (hW y).integrable_mul hF

private def shellFibreLinear : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_shellFibreAmplitude w hw C hC f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_shellFibreAmplitude w hw C hC (f + g)).coeFn_toLp,
      (memLp_shellFibreAmplitude w hw C hC f).coeFn_toLp,
      (memLp_shellFibreAmplitude w hw C hC g).coeFn_toLp,
      Lp.coeFn_add ((memLp_shellFibreAmplitude w hw C hC f).toLp _)
        ((memLp_shellFibreAmplitude w hw C hC g).toLp _),
      ae_shellFibre (Lp.coeFn_add f g), integrable_shellFibreIntegrand w hw C hC f,
      integrable_shellFibreIntegrand w hw C hC g] with y hfg hf hg hAdd hFib hIf hIg
    simp only [Pi.add_apply] at hAdd
    rw [hfg, hAdd, hf, hg]
    unfold shellFibreAmplitude
    rw [← integral_add hIf hIg]
    apply integral_congr_ae
    filter_upwards [hFib] with x hx
    simpa only [Pi.add_apply, mul_add] using congrArg (conj (w (x, y)) * ·) hx
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_shellFibreAmplitude w hw C hC (c • f)).coeFn_toLp,
      (memLp_shellFibreAmplitude w hw C hC f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_shellFibreAmplitude w hw C hC f).toLp _),
      ae_shellFibre (Lp.coeFn_smul c f)] with y hcf hf hSmul hFib
    simp only [RingHom.id_apply]
    simp only [Pi.smul_apply] at hSmul
    rw [hcf, hSmul, hf]
    unfold shellFibreAmplitude
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hFib] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx, mul_left_comm]

private theorem shellFibreLinear_bound (f : Lp ℂ 2 (μ.prod ν)) :
    ‖shellFibreLinear w hw C hC f‖ ≤ (C : ℝ) * ‖f‖ := by
  have hEq : (∫⁻ y, ‖shellFibreLinear w hw C hC f y‖ₑ ^ 2 ∂ν) =
      ∫⁻ y, ‖shellFibreAmplitude (μ := μ) w f y‖ₑ ^ 2 ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [(memLp_shellFibreAmplitude w hw C hC f).coeFn_toLp] with y h
    exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℕ)) h
  have h := shellFibreAmplitude_sq_bound w hw C hC f
  have hC' : (C : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((C : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [← hEq, lintegral_sq_enorm_Lp_eq, hC', ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h)

/-- A measurable family of shell tests with uniformly bounded row norms
defines a bounded operator on the full position-space wave. -/
def shellFibreOperator : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
  (shellFibreLinear w hw C hC).mkContinuous C (shellFibreLinear_bound w hw C hC)

theorem norm_shellFibreOperator_le :
    ‖shellFibreOperator (ν := ν) w hw C hC‖ ≤ (C : ℝ) :=
  (shellFibreLinear w hw C hC).mkContinuous_norm_le C.coe_nonneg
    (shellFibreLinear_bound w hw C hC)

theorem shellFibreOperator_ae (f : Lp ℂ 2 (μ.prod ν)) :
    shellFibreOperator w hw C hC f =ᵐ[ν] shellFibreAmplitude (μ := μ) w f :=
  (memLp_shellFibreAmplitude w hw C hC f).coeFn_toLp

end
end BoseEinstein

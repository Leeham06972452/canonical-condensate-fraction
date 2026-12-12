import BoseEinstein.HardSphereCellAnnihilation
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Inner products in one variable of a product wave

An L² wave on a product may be paired with a fixed wave in the first
variable. This defines a bounded linear map to the L² space of the
remaining variables.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem lintegral_sq_enorm_Lp_eq {γ : Type*} [MeasurableSpace γ] {m : Measure γ}
    (f : Lp ℂ 2 m) : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂m) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f),
    hTwo, ← ENNReal.rpow_mul_natCast, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [ENNReal.rpow_two]

/-- The inner product in the first variable as a function of the second. -/
def partialInnerProductAmplitude (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) (y : β) : ℂ :=
  ∫ x, conj (f x) * g (x, y) ∂μ

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem measurable_partialInnerProductIntegrand (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    Measurable (fun p : α × β ↦ conj (f p.1) * g p) :=
  ((continuous_star.measurable.comp (Lp.stronglyMeasurable f).measurable).comp
    measurable_fst).mul (Lp.stronglyMeasurable g).measurable

theorem integrable_partialInnerProductIntegrand_slice (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ conj (f x) * g (x, y)) μ := by
  have hf : MemLp (fun x ↦ conj (f x)) 2 μ := by
    refine (Lp.memLp f).mono
      (continuous_star.measurable.comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x ↦ (Complex.norm_conj (f x)).le)
  have h : Integrable (fun p : α × β ↦ conj (f p.1) * g p) (μ.prod ν) :=
    (hf.comp_fst ν).integrable_mul (Lp.memLp g)
  exact h.prod_left_ae

private theorem partialInnerProduct_sq_bound (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    (∫⁻ y, ‖partialInnerProductAmplitude f g y‖ₑ ^ 2 ∂ν) ≤
      ENNReal.ofReal (‖f‖ ^ 2) * ENNReal.ofReal (‖g‖ ^ 2) := by
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hGSq := hg.enorm.pow_const (2 : ℕ)
  let C := ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ
  have hC (y : β) : ‖partialInnerProductAmplitude f g y‖ₑ ^ 2 ≤
      C * (∫⁻ x, ‖g (x, y)‖ₑ ^ 2 ∂μ) :=
    enorm_integral_conj_mul_sq_le μ hf (hg.comp measurable_prodMk_right)
  calc
    _ ≤ ∫⁻ y, C * (∫⁻ x, ‖g (x, y)‖ₑ ^ 2 ∂μ) ∂ν := lintegral_mono hC
    _ = C * (∫⁻ p, ‖g p‖ₑ ^ 2 ∂μ.prod ν) := by
      rw [lintegral_const_mul _ (hGSq.lintegral_prod_left' (μ := μ)), ← lintegral_prod_symm' _ hGSq]
    _ = _ := by dsimp only [C]; rw [lintegral_sq_enorm_Lp_eq, lintegral_sq_enorm_Lp_eq]

private theorem memLp_partialInnerProductAmplitude (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    MemLp (partialInnerProductAmplitude f g) 2 ν := by
  have hMeas : AEStronglyMeasurable (partialInnerProductAmplitude f g) ν :=
    (measurable_partialInnerProductIntegrand f g).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hMeas).mpr ?_
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hTwo]
  simpa only [ENNReal.rpow_two] using
    (partialInnerProduct_sq_bound f g).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private theorem partialInnerProductAmplitude_add_ae (f : Lp ℂ 2 μ) (g h : Lp ℂ 2 (μ.prod ν)) :
    partialInnerProductAmplitude f (g + h) =ᵐ[ν]
      fun y ↦ partialInnerProductAmplitude f g y + partialInnerProductAmplitude f h y := by
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hAE := Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae (Lp.coeFn_add g h))
  filter_upwards [hAE, integrable_partialInnerProductIntegrand_slice f g,
    integrable_partialInnerProductIntegrand_slice f h] with y hEq hg hh
  unfold partialInnerProductAmplitude
  rw [← integral_add hg hh]
  apply integral_congr_ae
  filter_upwards [hEq] with x he
  change (g + h) (x, y) = g (x, y) + h (x, y) at he
  rw [he, mul_add]

private theorem partialInnerProductAmplitude_smul_ae (f : Lp ℂ 2 μ) (c : ℂ) (g : Lp ℂ 2 (μ.prod ν)) :
    partialInnerProductAmplitude f (c • g) =ᵐ[ν] fun y ↦ c * partialInnerProductAmplitude f g y := by
  have hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hAE := Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae (Lp.coeFn_smul c g))
  filter_upwards [hAE] with y hEq
  unfold partialInnerProductAmplitude
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hEq] with x he
  change (c • g) (x, y) = c * g (x, y) at he
  rw [he, mul_left_comm]

private def partialInnerProductLinear (f : Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 ν where
  toFun g := (memLp_partialInnerProductAmplitude f g).toLp (partialInnerProductAmplitude f g)
  map_add' g h := by
    apply Lp.ext
    filter_upwards [(memLp_partialInnerProductAmplitude f (g + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_partialInnerProductAmplitude f g).toLp _) ((memLp_partialInnerProductAmplitude f h).toLp _),
      (memLp_partialInnerProductAmplitude f g).coeFn_toLp, (memLp_partialInnerProductAmplitude f h).coeFn_toLp,
      partialInnerProductAmplitude_add_ae f g h] with y hAdd hLp hg hh hEq
    exact hAdd.trans (hEq.trans ((congrArg₂ (· + ·) hg hh).symm.trans hLp.symm))
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_partialInnerProductAmplitude f (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_partialInnerProductAmplitude f g).toLp _),
      (memLp_partialInnerProductAmplitude f g).coeFn_toLp,
      partialInnerProductAmplitude_smul_ae f c g] with y hScale hLp hg hEq
    exact hScale.trans (hEq.trans ((congrArg (c * ·) hg).symm.trans hLp.symm))

private theorem norm_partialInnerProductLinear_le (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    ‖partialInnerProductLinear f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hEq : (∫⁻ y, ‖partialInnerProductLinear f g y‖ₑ ^ 2 ∂ν) =
      ∫⁻ y, ‖partialInnerProductAmplitude f g y‖ₑ ^ 2 ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [(memLp_partialInnerProductAmplitude f g).coeFn_toLp] with y h
    exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℕ)) h
  have h := partialInnerProduct_sq_bound f g
  rw [← hEq, lintegral_sq_enorm_Lp_eq, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h)

/-- The bounded linear map given by pairing the first variable with a fixed wave. -/
def partialInnerProductL (f : Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
  (partialInnerProductLinear f).mkContinuous ‖f‖ (norm_partialInnerProductLinear_le f)

theorem norm_partialInnerProductL_le (f : Lp ℂ 2 μ) : ‖partialInnerProductL (ν := ν) f‖ ≤ ‖f‖ :=
  (partialInnerProductLinear f).mkContinuous_norm_le (norm_nonneg _) (norm_partialInnerProductLinear_le f)

theorem partialInnerProductL_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 (μ.prod ν)) :
    partialInnerProductL f g =ᵐ[ν] partialInnerProductAmplitude f g :=
  (memLp_partialInnerProductAmplitude f g).coeFn_toLp

end
end BoseEinstein

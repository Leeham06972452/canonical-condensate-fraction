import BoseEinstein.LocalStateIdentificationEntropy

/-!
# The conditional entropy transfer for a bounded observable
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ProbabilityTheory

private theorem integrable_of_pointwise_norm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hM)

/-- Replace the upper-mode conditional law by an independent reference law
when the conditionally centered observable has a uniform log-moment bound
under that reference. The bound uses the relative entropy against the
original product reference. -/
theorem abs_integral_sub_le_replace_conditional {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] (q : Measure Y) [IsProbabilityMeasure q]
    {f : X × Y → ℝ} (hf : Measurable f) {M C : ℝ} (hBound : ∀ z, ‖f z‖ ≤ M)
    (hC : 0 < C) (hKL : klDiv (μ ⊗ₘ κ) (ν.prod q) ≠ ⊤)
    (hExp : ∀ (x : X) (t : ℝ),
      (∫ y, Real.exp (t * (f (x, y) - (∫ w, f (x, w) ∂q))) ∂q) ≤ Real.exp (C * t ^ 2)) :
    |(∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod q))| ≤
      2 * Real.sqrt (C * (klDiv (μ ⊗ₘ κ) (ν.prod q)).toReal) := by
  let c (x : X) := ∫ y, f (x, y) ∂q
  let g (z : X × Y) := f z - c z.1
  have hc : Measurable c := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable g := hf.sub (hc.comp measurable_fst)
  have hSlice (x : X) : Integrable (fun y ↦ f (x, y)) q :=
    integrable_of_pointwise_norm_bound q (hf.comp (measurable_const.prodMk measurable_id))
      (fun y ↦ hBound (x, y))
  have hcBound (x : X) : ‖c x‖ ≤ M := by
    calc
      _ ≤ ∫ y, ‖f (x, y)‖ ∂q := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Y, M ∂q := integral_mono (hSlice x).norm (integrable_const M)
        (fun y ↦ hBound (x, y))
      _ = M := by simp
  have hgBound (z : X × Y) : ‖g z‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (hBound z) (hcBound z.1))
  have hFRef := integrable_of_pointwise_norm_bound (μ.prod q) hf hBound
  have hGRef := integrable_of_pointwise_norm_bound (μ.prod q) hg hgBound
  have hGAct := integrable_of_pointwise_norm_bound (μ ⊗ₘ κ) hg hgBound
  have hGRefMean : (∫ z, g z ∂(μ.prod q)) = 0 := by
    rw [integral_prod _ hGRef]
    have hzero (x : X) : (∫ y, g (x, y) ∂q) = 0 := by
      dsimp [g, c]
      rw [integral_sub (hSlice x) (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    simp_rw [hzero, integral_zero]
  have hGActMean : (∫ z, g z ∂(μ ⊗ₘ κ)) =
      (∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod q)) := by
    have hFst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
      ⟨measurable_fst, Measure.fst_compProd μ κ⟩
    have hcInt : Integrable c μ := integrable_of_pointwise_norm_bound μ hc hcBound
    have hcAct := hFst.integrable_comp_of_integrable hcInt
    change Integrable (fun z : X × Y ↦ c z.1) (μ ⊗ₘ κ) at hcAct
    have hCenterInt : (∫ z, c z.1 ∂(μ ⊗ₘ κ)) = ∫ x, c x ∂μ := by
      rw [← integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable, hFst.map_eq]
    dsimp only [g]
    rw [integral_sub (integrable_of_pointwise_norm_bound (μ ⊗ₘ κ) hf hBound) hcAct,
      hCenterInt, integral_prod f hFRef]
  have hExpInt (t : ℝ) : Integrable (fun z ↦ Real.exp (t * g z)) (μ.prod q) := by
    refine integrable_of_pointwise_norm_bound (μ.prod q) (measurable_const.mul hg).exp
      (M := Real.exp (|t| * (M + M))) (fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      t * g z ≤ |t * g z| := le_abs_self _
      _ = |t| * ‖g z‖ := by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgBound z) (abs_nonneg _)
  have hExpLog (t : ℝ) : Real.log (∫ z, Real.exp (t * g z) ∂(μ.prod q)) ≤ C * t ^ 2 := by
    have hExpBound : (∫ z, Real.exp (t * g z) ∂(μ.prod q)) ≤ Real.exp (C * t ^ 2) := by
      rw [integral_prod _ (hExpInt t)]
      calc
        _ ≤ ∫ _ : X, Real.exp (C * t ^ 2) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ integral_nonneg
            (fun _ ↦ Real.exp_nonneg _)) (integrable_const _) (Filter.Eventually.of_forall
              (fun x ↦ hExp x t))
        _ = _ := by simp
    simpa only [Real.log_exp] using Real.log_le_log (integral_exp_pos (hExpInt t)) hExpBound
  have hCost := klDiv_replace_conditional_le μ ν κ q
  have hKL' := ne_top_of_le_ne_top hKL hCost
  have hCompare := abs_integral_sub_le_of_centered_logExp (μ ⊗ₘ κ) (μ.prod q) hGAct hC hKL'
    (by simpa only [hGRefMean, sub_zero] using hExpInt)
    (by simpa only [hGRefMean, sub_zero] using hExpLog)
  rw [hGActMean, hGRefMean, sub_zero] at hCompare
  exact hCompare.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hKL hCost) hC.le)) (by norm_num))

/-- The independent upper-mode replacement bound for a complex observable,
using uniform log-moment bounds on both of its components. -/
theorem norm_integral_sub_le_replace_conditional {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] (q : Measure Y) [IsProbabilityMeasure q]
    {f : X × Y → ℂ} (hf : Measurable f) {M C : ℝ} (hBound : ∀ z, ‖f z‖ ≤ M)
    (hC : 0 < C) (hKL : klDiv (μ ⊗ₘ κ) (ν.prod q) ≠ ⊤)
    (hReExp : ∀ (x : X) (t : ℝ),
      (∫ y, Real.exp (t * ((f (x, y)).re - (∫ w, (f (x, w)).re ∂q))) ∂q) ≤
        Real.exp (C * t ^ 2))
    (hImExp : ∀ (x : X) (t : ℝ),
      (∫ y, Real.exp (t * ((f (x, y)).im - (∫ w, (f (x, w)).im ∂q))) ∂q) ≤
        Real.exp (C * t ^ 2)) :
    ‖(∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod q))‖ ≤
      4 * Real.sqrt (C * (klDiv (μ ⊗ₘ κ) (ν.prod q)).toReal) := by
  have hAct : Integrable f (μ ⊗ₘ κ) :=
    (integrable_const M).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hBound)
  have hRef : Integrable f (μ.prod q) :=
    (integrable_const M).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hBound)
  have hRe := abs_integral_sub_le_replace_conditional μ ν κ q (Complex.continuous_re.measurable.comp hf)
    (fun z ↦ (Complex.abs_re_le_norm (f z)).trans (hBound z)) hC hKL hReExp
  have hIm := abs_integral_sub_le_replace_conditional μ ν κ q (Complex.continuous_im.measurable.comp hf)
    (fun z ↦ (Complex.abs_im_le_norm (f z)).trans (hBound z)) hC hKL hImExp
  have hReIntegral (w : Measure (X × Y)) (hw : Integrable f w) :
      (∫ z, (Complex.re ∘ f) z ∂w) = (∫ z, f z ∂w).re := integral_re hw
  have hImIntegral (w : Measure (X × Y)) (hw : Integrable f w) :
      (∫ z, (Complex.im ∘ f) z ∂w) = (∫ z, f z ∂w).im := integral_im hw
  rw [hReIntegral _ hAct, hReIntegral _ hRef] at hRe
  rw [hImIntegral _ hAct, hImIntegral _ hRef] at hIm
  calc
    _ ≤ |((∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod q))).re| +
        |((∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod q))).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * Real.sqrt (C * (klDiv (μ ⊗ₘ κ) (ν.prod q)).toReal) +
        2 * Real.sqrt (C * (klDiv (μ ⊗ₘ κ) (ν.prod q)).toReal) := by
      rw [Complex.sub_re, Complex.sub_im]
      exact add_le_add hRe hIm
    _ = _ := by ring

end BoseEinstein

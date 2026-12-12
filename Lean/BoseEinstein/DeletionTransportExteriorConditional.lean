import BoseEinstein.DeletionTransportLikelihood

/-!
# Conditional resampling for deletion transport

The joint Gibbs law determines its exterior marginal. Resampling the selected
coordinates with a new normalized Gibbs weight uses that same exterior
marginal and changes only the conditional law.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- The conditional law of the selected coordinates at a fixed exterior value. -/
def deletionExteriorConditional (μ : Measure X) [SFinite μ] (f : Y × X → ℝ) :
    Kernel Y X :=
  (Kernel.const Y μ).withDensity fun y x ↦ ENNReal.ofReal
    (deletionNormalizedDensity μ (fun z ↦ f (y, z)) x)

/-- The exterior density obtained by integrating out the selected coordinates. -/
def deletionExteriorDensity (ν : Measure Y) (μ : Measure X) (f : Y × X → ℝ) (y : Y) : ℝ :=
  (∫ x, f (y, x) ∂μ) / ∫ p, f p ∂(ν.prod μ)

/-- The original exterior marginal, expressed by its partition integral. -/
def deletionExteriorMeasure (ν : Measure Y) (μ : Measure X) (f : Y × X → ℝ) : Measure Y :=
  ν.withDensity fun y ↦ ENNReal.ofReal (deletionExteriorDensity ν μ f y)

private theorem measurable_deletionExteriorSectionIntegral (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) : Measurable (fun y ↦ ∫ x, f (y, x) ∂μ) := by
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_deletionExteriorDensity (ν : Measure Y) (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) :
    Measurable (fun y ↦ ENNReal.ofReal (deletionExteriorDensity ν μ f y)) :=
  ((measurable_deletionExteriorSectionIntegral μ hf).div_const _).ennreal_ofReal

private theorem measurable_deletionExteriorConditionalDensity (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) : Measurable (Function.uncurry fun y x ↦
      ENNReal.ofReal (deletionNormalizedDensity μ (fun z ↦ f (y, z)) x)) := by
  exact (hf.div ((measurable_deletionExteriorSectionIntegral μ hf).comp
    measurable_fst)).ennreal_ofReal

theorem deletionExteriorConditional_apply (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) (y : Y) :
    deletionExteriorConditional μ f y = μ.withDensity (fun x ↦
      ENNReal.ofReal (deletionNormalizedDensity μ (fun z ↦ f (y, z)) x)) := by
  rw [deletionExteriorConditional,
    Kernel.withDensity_apply _ (measurable_deletionExteriorConditionalDensity μ hf),
    Kernel.const_apply]

instance (μ : Measure X) [SFinite μ] (f : Y × X → ℝ) :
    IsSFiniteKernel (deletionExteriorConditional μ f) := by
  unfold deletionExteriorConditional
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)

instance (ν : Measure Y) [SigmaFinite ν] (μ : Measure X) (f : Y × X → ℝ) :
    SigmaFinite (deletionExteriorMeasure ν μ f) := by
  unfold deletionExteriorMeasure
  exact SigmaFinite.withDensity_of_ne_top (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

/-- The conditional kernel has mass one where the section partition integral is positive. -/
theorem deletionExteriorConditional_apply_univ (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) {y : Y}
    (hZ : 0 < ∫ x, f (y, x) ∂μ) : deletionExteriorConditional μ f y Set.univ = 1 := by
  have hInt : Integrable (fun x ↦ f (y, x)) μ := by
    by_contra hn
    exact hZ.ne' (integral_undef hn)
  have hNInt : Integrable (deletionNormalizedDensity μ (fun x ↦ f (y, x))) μ :=
    hInt.div_const _
  have hN₀ : 0 ≤ᵐ[μ] deletionNormalizedDensity μ (fun x ↦ f (y, x)) :=
    Filter.Eventually.of_forall fun x ↦ div_nonneg (hf₀ (y, x)) hZ.le
  rw [deletionExteriorConditional_apply μ hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hNInt hN₀,
    deletionNormalizedDensity_integral hZ.ne', ENNReal.ofReal_one]

/-- The joint Gibbs law disintegrates as the exterior marginal followed by
the normalized section kernel. Zero-partition sections have zero exterior mass. -/
theorem deletionExteriorMeasure_compProd (ν : Measure Y) [SigmaFinite ν]
    (μ : Measure X) [SigmaFinite μ] {f : Y × X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) (hInt : Integrable f (ν.prod μ)) :
    (deletionExteriorMeasure ν μ f) ⊗ₘ (deletionExteriorConditional μ f) =
      (ν.prod μ).withDensity (fun p ↦ ENNReal.ofReal (deletionNormalizedDensity (ν.prod μ) f p)) := by
  let _ : IsSFiniteKernel ((Kernel.const Y μ).withDensity fun y x ↦ ENNReal.ofReal
      (deletionNormalizedDensity μ (fun z ↦ f (y, z)) x)) :=
    inferInstanceAs (IsSFiniteKernel (deletionExteriorConditional μ f))
  have hMargMeas := measurable_deletionExteriorDensity ν μ hf
  unfold deletionExteriorMeasure deletionExteriorConditional
  rw [Measure.withDensity_compProd_withDensity hMargMeas
    (measurable_deletionExteriorConditionalDensity μ hf), Measure.compProd_const]
  apply withDensity_congr_ae
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  swap
  · exact measurableSet_eq_fun ((hMargMeas.comp measurable_fst).mul
      (measurable_deletionExteriorConditionalDensity μ hf)) (hf.div_const _).ennreal_ofReal
  filter_upwards [hInt.prod_right_ae] with y hy
  have hZ₀ : 0 ≤ ∫ x, f (y, x) ∂μ := integral_nonneg (fun x ↦ hf₀ (y, x))
  rcases hZ₀.eq_or_lt with hZ | hZ
  · have hZero : ∀ᵐ x ∂μ, f (y, x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun x ↦ hf₀ (y, x))) hy).mp hZ.symm
    filter_upwards [hZero] with x hx
    simp [deletionExteriorDensity, deletionNormalizedDensity, ← hZ, hx]
  · filter_upwards with x
    have hDen₀ : 0 ≤ deletionExteriorDensity ν μ f y := div_nonneg hZ₀ (integral_nonneg hf₀)
    rw [← ENNReal.ofReal_mul hDen₀]
    congr 1
    unfold deletionExteriorDensity deletionNormalizedDensity
    by_cases hPart : (∫ p, f p ∂(ν.prod μ)) = 0
    · simp [hPart]
    · field_simp

/-- The original exterior marginal is concentrated on positive-partition sections. -/
theorem deletionExteriorMeasure_ae_partition_pos (ν : Measure Y) (μ : Measure X) [SFinite μ]
    {f : Y × X → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) :
    ∀ᵐ y ∂deletionExteriorMeasure ν μ f, 0 < ∫ x, f (y, x) ∂μ := by
  unfold deletionExteriorMeasure
  rw [ae_withDensity_iff (measurable_deletionExteriorDensity ν μ hf)]
  filter_upwards with y hy
  have hZ₀ : 0 ≤ ∫ x, f (y, x) ∂μ := integral_nonneg (fun x ↦ hf₀ (y, x))
  refine lt_of_le_of_ne hZ₀ (fun hy₀ ↦ hy ?_)
  simp [deletionExteriorDensity, ← hy₀]

/-- Resampling with any positive-partition Gibbs tilt preserves the exterior marginal. -/
theorem deletionExteriorMeasure_compProd_map_fst (ν : Measure Y) [SigmaFinite ν]
    (μ : Measure X) [SFinite μ] {f g : Y × X → ℝ}
    (hg : Measurable g) (hg₀ : ∀ p, 0 ≤ g p)
    (hZg : ∀ᵐ y ∂deletionExteriorMeasure ν μ f, 0 < ∫ x, g (y, x) ∂μ) :
    ((deletionExteriorMeasure ν μ f) ⊗ₘ (deletionExteriorConditional μ g)).map Prod.fst =
      deletionExteriorMeasure ν μ f := by
  ext s hs
  have hPre : (Prod.fst : Y × X → Y) ⁻¹' s = s ×ˢ Set.univ := by ext; simp
  rw [Measure.map_apply measurable_fst hs, hPre, Measure.compProd_apply_prod hs MeasurableSet.univ,
    ← setLIntegral_one]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hZg] with y hy
  exact deletionExteriorConditional_apply_univ μ hg hg₀ hy

/-- The original Gibbs law has the partition-weighted exterior marginal. -/
theorem deletionExteriorMeasure_eq_map_fst (ν : Measure Y) [SigmaFinite ν]
    (μ : Measure X) [SigmaFinite μ] {f : Y × X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) (hInt : Integrable f (ν.prod μ)) :
    ((ν.prod μ).withDensity (fun p ↦ ENNReal.ofReal
      (deletionNormalizedDensity (ν.prod μ) f p))).map Prod.fst = deletionExteriorMeasure ν μ f := by
  rw [← deletionExteriorMeasure_compProd ν μ hf hf₀ hInt]
  exact deletionExteriorMeasure_compProd_map_fst ν μ hf hf₀
    (deletionExteriorMeasure_ae_partition_pos ν μ hf hf₀)

/-- The conditional likelihood as a joint function of exterior and selected positions. -/
def deletionExteriorLikelihood (μ : Measure X) (f g : Y × X → ℝ) (p : Y × X) : ℝ :=
  deletionConditionalLikelihood μ (fun x ↦ f (p.1, x)) (fun x ↦ g (p.1, x)) p.2

/-- Resampling the selected coordinates with the tilted conditional kernel
is exactly the change of measure by the conditional likelihood. -/
theorem deletionExteriorMeasure_compProd_tilt_eq (ν : Measure Y) [SigmaFinite ν]
    (μ : Measure X) [SigmaFinite μ] {f g : Y × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p)
    (hInt : Integrable f (ν.prod μ))
    (hZg : ∀ᵐ y ∂deletionExteriorMeasure ν μ f, 0 < ∫ x, g (y, x) ∂μ)
    (hSupp : ∀ᵐ y ∂deletionExteriorMeasure ν μ f, ∀ᵐ x ∂μ, f (y, x) = 0 → g (y, x) = 0) :
    (deletionExteriorMeasure ν μ f) ⊗ₘ (deletionExteriorConditional μ g) =
      ((ν.prod μ).withDensity (fun p ↦ ENNReal.ofReal
        (deletionNormalizedDensity (ν.prod μ) f p))).withDensity
        (fun p ↦ ENNReal.ofReal (deletionExteriorLikelihood μ f g p)) := by
  let r (y : Y) (x : X) := ENNReal.ofReal (deletionExteriorLikelihood μ f g (y, x))
  have hr : Measurable (Function.uncurry r) := by
    have hPart := (measurable_deletionExteriorSectionIntegral μ hf).div
      (measurable_deletionExteriorSectionIntegral μ hg)
    exact ((hPart.comp measurable_fst).mul (hg.div hf)).ennreal_ofReal
  let _ : IsSFiniteKernel ((deletionExteriorConditional μ f).withDensity r) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [← deletionExteriorMeasure_compProd ν μ hf hf₀ hInt,
    ← Measure.compProd_withDensity (g := r) hr]
  apply Measure.compProd_congr
  filter_upwards [deletionExteriorMeasure_ae_partition_pos ν μ hf hf₀, hZg, hSupp] with y hy hz hs
  rw [Kernel.withDensity_apply _ hr, deletionExteriorConditional_apply μ hf,
    deletionExteriorConditional_apply μ hg]
  exact (deletionConditionalLikelihood_withDensity (hf.comp measurable_prodMk_left)
    (hg.comp measurable_prodMk_left) (Filter.Eventually.of_forall (fun x ↦ hf₀ (y, x))) hy hz hs).symm

end
end BoseEinstein

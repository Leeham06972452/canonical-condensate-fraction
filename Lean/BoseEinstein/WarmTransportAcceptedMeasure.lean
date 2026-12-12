import BoseEinstein.DeletionTransportAcceptedEndpointLaw

/-! The endpoint sampling and acceptance normalizations in the warm transport argument. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

variable {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]

/-- The conditional probability that a route draw is accepted. -/
def warmTransportRouteAcceptance (R : Kernel E D) (A : Set (E × D)) (y : E) : ℝ :=
  (R y).real ((Prod.mk y) ⁻¹' A)

theorem measurable_warmTransportRouteAcceptance (R : Kernel E D) [IsSFiniteKernel R] (A : Set (E × D))
    (hA : MeasurableSet A) : Measurable (warmTransportRouteAcceptance R A) :=
  (Kernel.measurable_kernel_prodMk_left (κ := R) hA).ennreal_toReal

theorem warmTransportRouteAcceptance_mem_Icc (R : Kernel E D) [IsMarkovKernel R]
    (A : Set (E × D)) (y : E) : warmTransportRouteAcceptance R A y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold warmTransportRouteAcceptance Measure.real
  exact (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (by simpa using measure_mono (μ := R y) (subset_univ ((Prod.mk y) ⁻¹' A)))).trans_eq
    ENNReal.toReal_one

/-- The environment marginal of the joint route draw weighted by the
common endpoint intensity and restricted to the acceptance event. -/
theorem warmTransportRouteAcceptedEnvironment_eq_map (ν : Measure E) [IsFiniteMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] (A : Set (E × D)) (hA : MeasurableSet A)
    (e δ : ℝ) {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c) :
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A) =
      (((ν.withDensity w) ⊗ₘ R).restrict A).map Prod.fst := by
  intro w
  have hw : Measurable w := (measurable_commonDeletionWeight ha hc).ennreal_ofReal
  have hProb : ∀ y, ENNReal.ofReal (warmTransportRouteAcceptance R A y) = R y ((Prod.mk y) ⁻¹' A) := by
    intro y
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hWeight : (fun y ↦ ENNReal.ofReal
      (commonDeletionWeight e δ (a y) (c y) * warmTransportRouteAcceptance R A y)) =
      fun y ↦ w y * R y ((Prod.mk y) ⁻¹' A) := by
    funext y
    rw [ENNReal.ofReal_mul' (warmTransportRouteAcceptance_mem_Icc R A y).1, hProb]
  ext S hS
  rw [deletionCommonAcceptedEnvironment, hWeight, withDensity_apply _ hS,
    Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS),
    Measure.compProd_apply ((measurable_fst hS).inter hA),
    lintegral_withDensity_eq_lintegral_mul _ hw
      (Kernel.measurable_kernel_prodMk_left ((measurable_fst hS).inter hA)),
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    congr 1
    congr 1
    ext z
    simp [hy]
  · rw [indicator_of_notMem hy]
    have he : Prod.mk y ⁻¹' (Prod.fst ⁻¹' S ∩ A) = ∅ := by
      ext z
      simp [hy]
    change 0 = w y * R y (Prod.mk y ⁻¹' (Prod.fst ⁻¹' S ∩ A))
    rw [he, measure_empty, mul_zero]

/-- Deleting an endpoint after the joint accepted draw has the same law
as applying the endpoint kernel to the accepted environment marginal. -/
theorem warmTransportRouteAcceptedLaw_eq_joint {Y : Type*} [MeasurableSpace Y]
    (ν : Measure E) [IsFiniteMeasure ν] (R : Kernel E D) [IsMarkovKernel R]
    (A : Set (E × D)) (hA : MeasurableSet A) (K : Kernel E Y)
    (e δ : ℝ) {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c) :
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    K ∘ₘ deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A) =
      K.comap (mγ := inferInstance) Prod.fst (@measurable_fst E D inferInstance inferInstance) ∘ₘ
        ((ν.withDensity w) ⊗ₘ R).restrict A := by
  intro w
  rw [warmTransportRouteAcceptedEnvironment_eq_map ν R A hA e δ ha hc]
  ext S hS
  rw [Measure.bind_apply hS K.aemeasurable, Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_map (K.measurable_coe hS) measurable_fst]
  rfl

/-- Each endpoint deletion preserves exactly the intensity-weighted
accepted mass, before any error estimate. -/
theorem warmTransportRouteAcceptedLaw_real_univ {Y : Type*} [MeasurableSpace Y]
    (ν : Measure E) [IsFiniteMeasure ν] (R : Kernel E D) [IsMarkovKernel R]
    (A : Set (E × D)) (hA : MeasurableSet A) (K : Kernel E Y) [IsMarkovKernel K]
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c) :
    (K ∘ₘ deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A)).real univ =
      ∫ y, commonDeletionWeight e δ (a y) (c y) * warmTransportRouteAcceptance R A y ∂ν := by
  let w (y : E) := commonDeletionWeight e δ (a y) (c y) * warmTransportRouteAcceptance R A y
  have hw : Measurable w := (measurable_commonDeletionWeight ha hc).mul
    (measurable_warmTransportRouteAcceptance R A hA)
  have hBound (y : E) : w y ∈ Icc (0 : ℝ) e := by
    have hCommon := commonDeletionWeight_mem_Icc hδ₀ hδ (a y) (c y)
    have hAccept := warmTransportRouteAcceptance_mem_Icc R A y
    exact ⟨mul_nonneg hCommon.1 hAccept.1,
      (mul_le_of_le_one_right hCommon.1 hAccept.2).trans hCommon.2⟩
  have hw₀ : ∀ᵐ y ∂ν, 0 ≤ w y := Filter.Eventually.of_forall fun y ↦ (hBound y).1
  have hwI : Integrable w ν := (integrable_const e).mono' hw.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (hBound y).1).symm ▸ (hBound y).2
  rw [measureReal_def, Measure.bind_apply MeasurableSet.univ K.aemeasurable]
  simp only [measure_univ, lintegral_one]
  change ((ν.withDensity fun y ↦ ENNReal.ofReal (w y)) univ).toReal = ∫ y, w y ∂ν
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hwI hw₀, ENNReal.toReal_ofReal (integral_nonneg_of_ae hw₀)]

variable {I : Type*}

/-- The available mass of one endpoint label is its unary terminal
probability divided by the marking probability and terminal volume. -/
def warmTransportEndpointLabelWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) (α : ℝ) (labels : E → Finset I)
    (unary : I → E × X → ℝ) (i : I) (y : E) : ℝ :=
  if i ∈ labels y then (∫ x in U, unary i (y, x) ∂μ) / (α * μ.real U) else 0

theorem measurable_warmTransportEndpointLabelWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (U : Set X) (α : ℝ) (labels : E → Finset I)
    (unary : I → E × X → ℝ) (hLabels : ∀ i, MeasurableSet {y | i ∈ labels y})
    (hUnary : ∀ i, Measurable (unary i)) (i : I) :
    Measurable (warmTransportEndpointLabelWeight μ U α labels unary i) :=
  (((hUnary i).stronglyMeasurable.integral_prod_right' (ν := μ.restrict U)).measurable.div_const _).ite
    (hLabels i) measurable_const

omit [MeasurableSpace E] in
theorem warmTransportEndpointLabelWeight_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) {α : ℝ} (hα : 0 ≤ α) (labels : E → Finset I)
    (unary : I → E × X → ℝ) (hUnary : ∀ i p, 0 ≤ unary i p) (i : I) (y : E) :
    0 ≤ warmTransportEndpointLabelWeight μ U α labels unary i y := by
  unfold warmTransportEndpointLabelWeight
  split
  · exact div_nonneg (integral_nonneg fun x ↦ hUnary i (y, x)) (mul_nonneg hα ENNReal.toReal_nonneg)
  · exact le_rfl

variable [Fintype I]

omit [MeasurableSpace E] in
theorem deletionLabelWeight_warmTransportEndpointLabelWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) (α : ℝ) (labels : E → Finset I)
    (unary : I → E × X → ℝ) (y : E) :
    deletionLabelWeight (warmTransportEndpointLabelWeight μ U α labels unary) y =
      deletionEndpointIntensity (μ := μ) (labels y) U α (fun i x ↦ unary i (y, x)) := by
  classical
  unfold deletionLabelWeight warmTransportEndpointLabelWeight deletionEndpointIntensity
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]

omit [MeasurableSpace E] in
/-- The normalized sampler uses the terminal hit probability as its
label law, with the volume and marking factors cancelling. -/
theorem warmTransportEndpointLabelWeight_div_eq_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) {α : ℝ} (h : α * μ.real U ≠ 0)
    (labels : E → Finset I) (unary : I → E × X → ℝ) (i : I) (y : E) :
    warmTransportEndpointLabelWeight μ U α labels unary i y /
        deletionLabelWeight (warmTransportEndpointLabelWeight μ U α labels unary) y =
      deletionEndpointLabelProbability (μ := μ) (labels y) U (fun j x ↦ unary j (y, x)) i := by
  classical
  rw [deletionLabelWeight_warmTransportEndpointLabelWeight]
  unfold warmTransportEndpointLabelWeight deletionEndpointLabelProbability deletionEndpointIntensity
  by_cases hi : i ∈ labels y
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact div_div_div_cancel_right₀ h _ _
  · simp [hi]

/-- Sampling a label using its unary terminal mass under the total
terminal intensity recovers the sum of the individual deletion laws. -/
theorem warmTransportEndpointSampler_comp_intensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure E) (μ : Measure X) [SFinite μ] (U : Set X) {α : ℝ} (hα : 0 ≤ α)
    (labels : E → Finset I) (unary : I → E × X → ℝ)
    (hLabels : ∀ i, MeasurableSet {y | i ∈ labels y})
    (hUnary : ∀ i, Measurable (unary i)) (h₀ : ∀ i p, 0 ≤ unary i p)
    (K : I → Kernel E Y) (fallback : Kernel E Y) :
    let w := warmTransportEndpointLabelWeight μ U α labels unary
    let hW := measurable_warmTransportEndpointLabelWeight μ U α labels unary hLabels hUnary
    let L (y : E) := deletionEndpointIntensity (μ := μ) (labels y) U α (fun i x ↦ unary i (y, x))
    deletionEndpointSampler K fallback w hW ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (L y)) =
      ∑ i, K i ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (w i y)) := by
  intro w hW L
  have hL : L = deletionLabelWeight w := funext fun y ↦
    (deletionLabelWeight_warmTransportEndpointLabelWeight μ U α labels unary y).symm
  rw [hL]
  exact deletionEndpointSampler_comp_withDensity ν K fallback w hW
    (warmTransportEndpointLabelWeight_nonneg μ U hα labels unary h₀)

end
end BoseEinstein

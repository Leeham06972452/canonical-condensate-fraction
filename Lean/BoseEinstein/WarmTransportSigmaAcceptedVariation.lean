import BoseEinstein.WarmTransportSigmaAcceptedDraw

/-! # Variation of accepted readouts on dependent retained strata -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)] [MeasurableSpace Y]

private theorem isFiniteMeasure_withDensity_of_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : B < ∞) (hf : ∀ x, f x ≤ B) : IsFiniteMeasure (μ.withDensity f) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono hf).trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top hB (measure_lt_top _ _))

/-- The joint accepted draw has finite mass for any finite weighted family of held measures. -/
theorem isFiniteMeasure_warmTransportSigmaAcceptedJoint (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)] (hw : ∀ j, w j ≠ ∞)
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (a c : ∀ j, E j → ℝ) :
    IsFiniteMeasure (warmTransportSigmaAcceptedJoint w ν R A e δ a c) := by
  let weight (j : J) (y : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y))
  let _ (j : J) : IsFiniteMeasure ((ν j).withDensity (weight j)) :=
    isFiniteMeasure_withDensity_of_bounded (ν j) ENNReal.ofReal_lt_top fun y ↦
      ENNReal.ofReal_le_ofReal (commonDeletionWeight_mem_Icc hδ₀ hδ (a j y) (c j y)).2
  exact isFiniteMeasure_deletionSigmaEnvironment w
    (fun j ↦ (((ν j).withDensity (weight j)) ⊗ₘ R j).restrict (A j)) hw

/-- Conditioning on the accepted route reweights the held law by a bounded density. -/
theorem isFiniteMeasure_warmTransportSigmaAcceptedEnvironment (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)] (hw : ∀ j, w j ≠ ∞)
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (a c : ∀ j, E j → ℝ) :
    IsFiniteMeasure (deletionCommonAcceptedEnvironment (deletionSigmaEnvironment w ν) e δ
      (fun y ↦ a y.1 y.2) (fun y ↦ c y.1 y.2) (fun y ↦ warmTransportRouteAcceptance (R y.1) (A y.1) y.2)) := by
  let _ := isFiniteMeasure_deletionSigmaEnvironment w ν hw
  apply isFiniteMeasure_withDensity_of_bounded (deletionSigmaEnvironment w ν) ENNReal.ofReal_lt_top
  intro y
  have hWeight := commonDeletionWeight_mem_Icc hδ₀ hδ (a y.1 y.2) (c y.1 y.2)
  have hAccept := warmTransportRouteAcceptance_mem_Icc (R y.1) (A y.1) y.2
  exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hWeight.1 hAccept.2).trans hWeight.2)

/-- A property of the original route draw on accepted, positive-intensity outcomes holds
almost everywhere for the joint accepted law. -/
theorem warmTransportSigmaAcceptedJoint_ae (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    (hA : ∀ j, MeasurableSet (A j)) (e δ : ℝ) {a c : ∀ j, E j → ℝ}
    (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j)) {P : (Σ j, E j × D j) → Prop}
    (h : ∀ j, ∀ᵐ z ∂(ν j ⊗ₘ R j), z ∈ A j → 0 < commonDeletionWeight e δ (a j z.1) (c j z.1) → P ⟨j, z⟩) :
    ∀ᵐ z ∂warmTransportSigmaAcceptedJoint w ν R A e δ a c, P z := by
  apply deletionSigmaEnvironment_ae
  intro j
  let weight (y : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y))
  have hWeight : Measurable weight := (measurable_commonDeletionWeight (ha j) (hc j)).ennreal_ofReal
  have hProdWeight : Measurable (fun z : E j × D j ↦ weight z.1) := hWeight.comp measurable_fst
  change ∀ᵐ z ∂(((ν j).withDensity weight) ⊗ₘ R j).restrict (A j), P ⟨j, z⟩
  rw [ae_restrict_iff' (hA j), Measure.withDensity_compProd hWeight,
    ae_withDensity_iff hProdWeight]
  exact (h j).mono fun z hz hzWeight hzA ↦ hz hzA (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hzWeight))

/-- The accepted error integral is a weighted integral over the original route draw in each stratum. -/
theorem lintegral_warmTransportSigmaAcceptedJoint (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    (hA : ∀ j, MeasurableSet (A j)) (e δ : ℝ) {a c : ∀ j, E j → ℝ}
    (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j))
    (ε : ∀ j, E j × D j → ℝ≥0∞) (hε : ∀ j, Measurable (ε j)) :
    (∫⁻ z, ε z.1 z.2 ∂warmTransportSigmaAcceptedJoint w ν R A e δ a c) =
      ∑ j, w j * ∫⁻ z, ENNReal.ofReal (commonDeletionWeight e δ (a j z.1) (c j z.1)) *
        (A j).indicator (ε j) z ∂(ν j ⊗ₘ R j) := by
  unfold warmTransportSigmaAcceptedJoint
  rw [lintegral_deletionSigmaEnvironment _ _ (measurable_deletionSigmaFamily hε)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun x ↦ w j * x) ?_
  let weight (y : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y))
  have hWeight : Measurable weight := (measurable_commonDeletionWeight (ha j) (hc j)).ennreal_ofReal
  have hProd : ((ν j).withDensity weight) ⊗ₘ R j = (ν j ⊗ₘ R j).withDensity (weight ∘ Prod.fst) :=
    Measure.withDensity_compProd hWeight
  change (∫⁻ z in A j, ε j z ∂((ν j).withDensity weight ⊗ₘ R j)) = _
  rw [← lintegral_indicator (hA j), hProd,
    lintegral_withDensity_eq_lintegral_mul _ (hWeight.comp measurable_fst) ((hε j).indicator (hA j))]
  rfl

/-- The difference between accepted readouts is bounded by their conditional variation
integrated against the original joint law of held coordinates and accepted routes. -/
theorem warmTransportSigmaAcceptedReadout_totalVariation_le
    (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)] (hw : ∀ j, w j ≠ ∞)
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    (hA : ∀ j, MeasurableSet (A j))
    (L₁ L₂ : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (L₁ j)] [∀ j, IsMarkovKernel (L₂ j)]
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) {a c : ∀ j, E j → ℝ}
    (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j)) (ε : ∀ j, E j × D j → ℝ≥0∞) :
    let accept (y : Σ j, E j) := warmTransportRouteAcceptance (R y.1) (A y.1) y.2
    let acc := deletionCommonAcceptedEnvironment (deletionSigmaEnvironment w ν) e δ
      (fun y ↦ a y.1 y.2) (fun y ↦ c y.1 y.2) accept
    let _ := isFiniteMeasure_warmTransportSigmaAcceptedEnvironment w ν hw R A hδ₀ hδ a c
    let joint := warmTransportSigmaAcceptedJoint w ν R A e δ a c
    let T₁ := warmTransportSigmaAcceptedReadout R A L₁
    let T₂ := warmTransportSigmaAcceptedReadout R A L₂
    let _ := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L₁
    let _ := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L₂
    (∀ᵐ z ∂joint, ((L₁ z.1 z.2).toSignedMeasure - (L₂ z.1 z.2).toSignedMeasure).totalVariation univ ≤ ε z.1 z.2) →
    ((T₁ ∘ₘ acc).toSignedMeasure - (T₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤
      ∫⁻ z, ε z.1 z.2 ∂joint := by
  intro accept acc hAcc joint T₁ T₂ hT₁ hT₂ hRoute
  let _ : IsFiniteMeasure joint := isFiniteMeasure_warmTransportSigmaAcceptedJoint w ν hw R A hδ₀ hδ a c
  have hReadout (L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (L j)] :
      let _ := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L
      (warmTransportSigmaAcceptedReadout R A L ∘ₘ acc).toSignedMeasure =
        (deletionSigmaKernel L ∘ₘ joint).toSignedMeasure := by
    intro hL
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
      warmTransportSigmaAcceptedReadout_comp w ν R A hA L e δ ha hc]
  rw [hReadout L₁, hReadout L₂]
  exact deletionKernelMixture_totalVariation_le_lintegral joint (deletionSigmaKernel L₁)
    (deletionSigmaKernel L₂) (fun z ↦ ε z.1 z.2) hRoute

end
end BoseEinstein

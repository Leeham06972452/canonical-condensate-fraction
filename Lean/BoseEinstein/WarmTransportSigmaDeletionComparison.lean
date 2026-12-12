import BoseEinstein.WarmTransportAcceptedTerminalVariation
import BoseEinstein.WarmTransportSigmaRouteVariation

/-! # Comparing the full warm endpoint laws from the original strata -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {J Y : Type*} {E D : J → Type*}
  [Fintype J] [MeasurableSpace Y] [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (D j)]

omit [Fintype J] in
private theorem isFiniteMeasure_warmTransportAcceptedStratum
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)] (A : ∀ j, Set (E j × D j))
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (a c : ∀ j, E j → ℝ) :
    ∀ j, IsFiniteMeasure
      ((((ν j).withDensity fun x ↦ ENNReal.ofReal (commonDeletionWeight e δ (a j x) (c j x))) ⊗ₘ R j).restrict
        (A j)) := by
  intro j
  let f (x : E j) := ENNReal.ofReal (commonDeletionWeight e δ (a j x) (c j x))
  have hμ : IsFiniteMeasure ((ν j).withDensity f) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal e) fun x ↦ ?_).trans_lt ?_
    · exact ENNReal.ofReal_le_ofReal (commonDeletionWeight_mem_Icc hδ₀ hδ (a j x) (c j x)).2
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν j) univ)
  infer_instance

set_option maxHeartbeats 1900000 in
/-- Compare the two endpoint laws using their intensity-weighted margins
and the integrated variation on each original accepted stratum.
The common route error is multiplied by at most the target intensity,
independently of the number and weights of the strata. -/
theorem warmTransportSigmaDeletion_totalVariation_le
    (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (w : J → ℝ≥0) (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)]
    (R : ∀ j, Kernel (E j) (D j)) [∀ j, IsMarkovKernel (R j)]
    (A : ∀ j, Set (E j × D j)) (hA : ∀ j, MeasurableSet (A j))
    (K L : ∀ j, Kernel (E j × D j) Y) [∀ j, IsMarkovKernel (K j)] [∀ j, IsMarkovKernel (L j)]
    {a c : ∀ j, E j → ℝ} (ha : ∀ j, Measurable (a j)) (hc : ∀ j, Measurable (c j))
    (ha₀ : ∀ j, ∀ᵐ y ∂ν j, 0 ≤ a j y) (hc₀ : ∀ j, ∀ᵐ y ∂ν j, 0 ≤ c j y)
    {e δ errA errC reject marginA marginC change : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (hMarginA : 0 ≤ marginA) (hMarginC : 0 ≤ marginC)
    (hChange : 0 ≤ change) :
    let w' (j : J) := (w j : ℝ≥0∞)
    let μ := deletionSigmaEnvironment w' ν
    ∀ [IsProbabilityMeasure μ],
    let a' (y : Σ j, E j) := a y.1 y.2
    let c' (y : Σ j, E j) := c y.1 y.2
    let accept (y : Σ j, E j) := warmTransportRouteAcceptance (R y.1) (A y.1) y.2
    (haI : Integrable a' μ) → (hcI : Integrable c' μ) →
    (∫ y, |a' y - e| ∂μ) ≤ errA → (∫ y, |c' y - e| ∂μ) ≤ errC →
    (∫ y, 1 - accept y ∂μ) ≤ reject →
    let μA := μ.withDensity fun y ↦ ENNReal.ofReal (a' y)
    let μC := μ.withDensity fun y ↦ ENNReal.ofReal (c' y)
    let _ : IsFiniteMeasure μA := isFiniteMeasure_deletionIntensity μ haI (deletionSigmaEnvironment_ae ha₀)
    let _ : IsFiniteMeasure μC := isFiniteMeasure_deletionIntensity μ hcI (deletionSigmaEnvironment_ae hc₀)
    let T₁ := warmTransportSigmaAcceptedReadout R A K
    let T₂ := warmTransportSigmaAcceptedReadout R A L
    let _ : IsMarkovKernel T₁ := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA K
    let _ : IsMarkovKernel T₂ := isMarkovKernel_warmTransportSigmaAcceptedReadout R A hA L
    (P.toSignedMeasure - (T₁ ∘ₘ μA).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal marginA →
    (Q.toSignedMeasure - (T₂ ∘ₘ μC).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal marginC →
    let G (j : J) := ((((ν j).withDensity fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a j y) (c j y)))
      ⊗ₘ R j).restrict (A j))
    let _ : ∀ j, IsFiniteMeasure (G j) := isFiniteMeasure_warmTransportAcceptedStratum ν R A hδ₀ hδ a c
    (∀ j, ((K j ∘ₘ G j).toSignedMeasure - (L j ∘ₘ G j).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal change * G j univ) →
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (marginA + marginC + change * e + 5 * (errA + errC) + 2 * e * reject) := by
  intro w' μ hμ a' c' accept haI hcI hErrA hErrC hReject μA μC hμA hμC T₁ T₂ hT₁ hT₂ hF hG G hFinite hLocal
  have he : 0 ≤ e := hδ₀.trans hδ
  have hAccept : Measurable accept := measurable_deletionSigmaFamily fun j ↦
    measurable_warmTransportRouteAcceptance (R j) (A j) (hA j)
  have hProb : ∀ᵐ y ∂μ, accept y ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun y ↦ warmTransportRouteAcceptance_mem_Icc (R y.1) (A y.1) y.2
  have hMass : (∑ j, w' j * G j univ) ≤ ENNReal.ofReal e := by
    have h := warmTransportSigmaAcceptedJoint_univ_le w' ν R A hδ₀ hδ a c
    change deletionSigmaEnvironment w' G univ ≤ ENNReal.ofReal e * μ univ at h
    rwa [deletionSigmaEnvironment_univ, measure_univ, mul_one] at h
  have hSum : (∑ j, w' j * (ENNReal.ofReal change * G j univ)) ≤ ENNReal.ofReal (change * e) := by
    calc
      _ = ENNReal.ofReal change * ∑ j, w' j * G j univ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ac_rfl
      _ ≤ _ := by rw [ENNReal.ofReal_mul hChange]; exact mul_le_mul' le_rfl hMass
  have hTV := warmTransportSigmaAcceptedReadout_totalVariation_le_of_strata w ν R A hA K L hδ₀ hδ ha hc
    (fun j ↦ ENNReal.ofReal change * G j univ) hLocal
  let acc := deletionCommonAcceptedEnvironment μ e δ a' c' accept
  let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment μ hδ₀ hδ
    (deletionSigmaEnvironment_ae ha₀) (deletionSigmaEnvironment_ae hc₀) hProb
  exact warmTransportTerminalVariation_le_of_acceptedLaws P Q μ T₁ T₂
    (measurable_deletionSigmaFamily ha) (measurable_deletionSigmaFamily hc) hAccept haI hcI
    (deletionSigmaEnvironment_ae ha₀) (deletionSigmaEnvironment_ae hc₀) hProb hδ₀ hδ hMarginA hMarginC
    (mul_nonneg hChange he) hErrA hErrC hReject (hTV.trans hSum) hF hG

end
end BoseEinstein

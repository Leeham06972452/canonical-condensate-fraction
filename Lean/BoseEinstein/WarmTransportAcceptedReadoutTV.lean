import BoseEinstein.WarmTransportAcceptedDrawKernel
import BoseEinstein.WarmTransportMutualTV

/-! Averaging the two route-dependent deletion readouts on the measured
accepted event and composing the two centered changes. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]

/-- The error of the two actual route readouts is integrated against the
joint accepted draw, carrying the common endpoint intensity. -/
theorem warmTransportAcceptedReadout_totalVariation_le
    (ν : Measure E) [IsFiniteMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (J₁ J₂ : Kernel (E × D) Y) [IsMarkovKernel J₁] [IsMarkovKernel J₂]
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    (ε : E × D → ℝ≥0∞) :
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    let joint := ((ν.withDensity w ⊗ₘ R).restrict A)
    let acc := deletionCommonAcceptedEnvironment ν e δ a c (warmTransportRouteAcceptance R A)
    let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀
      (Eventually.of_forall (warmTransportRouteAcceptance_mem_Icc R A))
    let T₁ := warmTransportAcceptedReadout R A J₁
    let T₂ := warmTransportAcceptedReadout R A J₂
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₁
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₂
    (∀ᵐ z ∂joint, ((J₁ z).toSignedMeasure - (J₂ z).toSignedMeasure).totalVariation univ ≤ ε z) →
    ((T₁ ∘ₘ acc).toSignedMeasure - (T₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤
      ∫⁻ z, ε z ∂joint := by
  intro w joint acc hFinite T₁ T₂ hT₁ hT₂ hRoute
  let _ := isMarkovKernel_warmTransportAcceptedDrawKernel R A hA
  have hJoint : acc ⊗ₘ warmTransportAcceptedDrawKernel R A = joint :=
    warmTransportAcceptedDrawKernel_joint R A ν hA e δ ha hc
  let _ : IsFiniteMeasure joint := hJoint ▸ inferInstanceAs
    (IsFiniteMeasure (acc ⊗ₘ warmTransportAcceptedDrawKernel R A))
  have h₁ : T₁ ∘ₘ acc = J₁ ∘ₘ joint := warmTransportAcceptedReadout_comp R A ν hA J₁ e δ ha hc
  have h₂ : T₂ ∘ₘ acc = J₂ ∘ₘ joint := warmTransportAcceptedReadout_comp R A ν hA J₂ e δ ha hc
  have hSigned₁ : (T₁ ∘ₘ acc).toSignedMeasure = (J₁ ∘ₘ joint).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, h₁]
  have hSigned₂ : (T₂ ∘ₘ acc).toSignedMeasure = (J₂ ∘ₘ joint).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, h₂]
  rw [hSigned₁, hSigned₂]
  exact deletionKernelMixture_totalVariation_le_lintegral joint J₁ J₂ ε hRoute

/-- The two centered likelihood costs and the integrated route
comparison bound the common accepted endpoint variation. -/
theorem warmTransportAcceptedReadout_totalVariation_le_of_centeredMoments
    (ν : Measure E) [IsProbabilityMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (K₁ K₂ : Kernel E Y) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (J₁ J₂ : Kernel (E × D) Y) [IsMarkovKernel J₁] [IsMarkovKernel J₂]
    {e δ V₁ V₂ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (he : e ≤ 1)
    {a c C₁ C₂ : E → ℝ} (ha : Measurable a) (hc : Measurable c)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (hC₁₀ : ∀ᵐ y ∂ν, 0 ≤ C₁ y) (hC₂₀ : ∀ᵐ y ∂ν, 0 ≤ C₂ y)
    (hInt₁ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (c y) * C₁ y) ν)
    (hInt₂ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (c y) * C₂ y) ν)
    (hMoment₁ : (∫ y, commonDeletionWeight e δ (a y) (c y) * C₁ y ∂ν) ≤ V₁)
    (hMoment₂ : (∫ y, commonDeletionWeight e δ (a y) (c y) * C₂ y ∂ν) ≤ V₂)
    (ε : E × D → ℝ≥0∞) :
    let accept := warmTransportRouteAcceptance R A
    let w := fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))
    let joint := ((ν.withDensity w ⊗ₘ R).restrict A)
    let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
    let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀
      (Eventually.of_forall (warmTransportRouteAcceptance_mem_Icc R A))
    let T₁ := warmTransportAcceptedReadout R A J₁
    let T₂ := warmTransportAcceptedReadout R A J₂
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₁
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₂
    (∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((K₁ y).toSignedMeasure - (T₁ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₁ y))) →
    (∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((T₂ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₂ y))) →
    (∀ᵐ z ∂joint, ((J₁ z).toSignedMeasure - (J₂ z).toSignedMeasure).totalVariation univ ≤ ε z) →
    ((K₁ ∘ₘ acc).toSignedMeasure - (K₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (Real.sqrt V₁) + (∫⁻ z, ε z ∂joint) + ENNReal.ofReal (Real.sqrt V₂) := by
  intro accept w joint acc hFinite T₁ T₂ hT₁ hT₂ hErr₁ hErr₂ hRoute
  let M (y : E) := commonDeletionWeight e δ (a y) (c y)
  have hM : Measurable M := measurable_commonDeletionWeight ha hc
  have hAccept : Measurable accept := measurable_warmTransportRouteAcceptance R A hA
  have hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall (warmTransportRouteAcceptance_mem_Icc R A)
  have hBounds : ∀ᵐ y ∂ν, M y ∈ Icc (0 : ℝ) 1 := Eventually.of_forall fun y ↦
    let h := commonDeletionWeight_mem_Icc hδ₀ hδ (a y) (c y)
    ⟨h.1, h.2.trans he⟩
  let _ : IsFiniteMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (M y * accept y))) := hFinite
  have hFirst := warmTransportAcceptedKernel_centeredTotalVariation_le ν K₁ T₁ hM hAccept
    hC₁ hBounds hProb hC₁₀ hInt₁ hMoment₁ hErr₁
  have hLast := warmTransportAcceptedKernel_centeredTotalVariation_le ν T₂ K₂ hM hAccept
    hC₂ hBounds hProb hC₂₀ hInt₂ hMoment₂ hErr₂
  have hMiddle := warmTransportAcceptedReadout_totalVariation_le ν R hA J₁ J₂ hδ₀ hδ
    ha hc ha₀ hc₀ ε hRoute
  exact deletionTransport_totalVariation_le _ _ _ _ hFirst hLast hMiddle

end
end BoseEinstein

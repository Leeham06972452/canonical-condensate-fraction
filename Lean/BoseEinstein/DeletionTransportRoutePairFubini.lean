import BoseEinstein.DeletionTransportConditionalTorusOverlap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Removing the exposed exterior from a route-pair overlap -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- Conditioning on the complement of the union of the two routes and
integrating there gives a bound and integrability for the original
pair of likelihoods under the normalized full Gibbs law. -/
theorem deletionSectionLikelihood_pair_le_of_exterior
    (μ : Measure X) [IsFiniteMeasure μ] (S T : Finset I)
    (F G₁ G₂ : (I → X) → ℝ)
    (hF : Measurable F) (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    (hf₀ : ∀ v, 0 ≤ F v) (hg₁₀ : ∀ v, 0 ≤ G₁ v) (hg₂₀ : ∀ v, 0 ≤ G₂ v)
    (hInt : Integrable F (Measure.pi fun _ : I ↦ μ)) (K : ℝ) :
    let U := S ∪ T
    let split := splitConfinedGroups (fun _ : I ↦ X) U
    let μU := Measure.pi (fun _ : U ↦ μ)
    let μc := Measure.pi (fun _ : {i // i ∉ U} ↦ μ)
    let μI := Measure.pi (fun _ : I ↦ μ)
    let base := μI.withDensity (fun w ↦ ENNReal.ofReal (deletionNormalizedDensity μI F w))
    let ext := deletionExteriorMeasure μc μU (F ∘ split.symm)
    let conditional := deletionExteriorConditional μU (F ∘ split.symm)
    let pair := fun v ↦ deletionSectionLikelihood (fun _ : I ↦ μ) S F G₁ v *
      deletionSectionLikelihood (fun _ : I ↦ μ) T F G₂ v
    IsProbabilityMeasure base →
    (∀ᵐ y ∂ext, 0 < ∫ v, F (split.symm (y, v)) ∂μU →
      Integrable (fun v ↦ pair (split.symm (y, v))) (conditional y) ∧
        (∫ v, pair (split.symm (y, v)) ∂conditional y) ≤ K) →
    Integrable pair base ∧ (∫ v, pair v ∂base) ≤ K := by
  intro U split μU μc μI base ext conditional pair hProb hCond
  let h := pair ∘ split.symm
  let Fsplit := F ∘ split.symm
  have hMap : MeasurePreserving split μI (μc.prod μU) :=
    measurePreserving_splitConfinedGroups U (fun _ : I ↦ μ)
  have hBaseMap : (ext ⊗ₘ conditional) = base.map split :=
    deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups U (fun _ : I ↦ μ) hF hf₀ hInt
  have hFsplit : Measurable Fsplit := hF.comp split.symm.measurable
  have hSame : ((μc.prod μU).withDensity (fun p ↦ ENNReal.ofReal
      (deletionNormalizedDensity (μc.prod μU) Fsplit p))).map Prod.fst = ext :=
    deletionExteriorMeasure_eq_map_fst μc μU hFsplit (fun p ↦ hf₀ (split.symm p))
      ((hMap.symm split).integrable_comp_of_integrable hInt)
  have hCompProd : (ext ⊗ₘ conditional) =
      (μc.prod μU).withDensity (fun p ↦ ENNReal.ofReal
          (deletionNormalizedDensity (μc.prod μU) Fsplit p)) :=
    deletionExteriorMeasure_compProd μc μU hFsplit (fun p ↦ hf₀ (split.symm p))
      ((hMap.symm split).integrable_comp_of_integrable hInt)
  have hMapExt : ext = (base.map split).map Prod.fst := by
    rw [← hBaseMap, hCompProd, hSame]
  have : IsProbabilityMeasure ext := by
    rw [hMapExt]
    infer_instance
  have hL (S' : Finset I) (G : (I → X) → ℝ) (hG : Measurable G) :
      Measurable (deletionSectionLikelihood (fun _ : I ↦ μ) S' F G) :=
    ((measurable_deletionSectionPartition _ S' hF).div
      (measurable_deletionSectionPartition _ S' hG)).mul (hG.div hF)
  have hL₀ (S' : Finset I) (G : (I → X) → ℝ) (hG : ∀ v, 0 ≤ G v)
      (v : I → X) : 0 ≤ deletionSectionLikelihood (fun _ : I ↦ μ) S' F G v := by
    refine mul_nonneg (div_nonneg ?_ ?_) (div_nonneg (hG v) (hf₀ v))
    · exact integral_nonneg fun w ↦ hf₀ (deletionSectionUpdate S' v w)
    · exact integral_nonneg fun w ↦ hG (deletionSectionUpdate S' v w)
  have hMeas : Measurable h :=
    ((hL S G₁ hG₁).mul (hL T G₂ hG₂)).comp split.symm.measurable
  have h₀ (p : _ × _) : 0 ≤ h p :=
    mul_nonneg (hL₀ S G₁ hg₁₀ (split.symm p)) (hL₀ T G₂ hg₂₀ (split.symm p))
  have hBound : ∀ᵐ y ∂ext,
      Integrable (fun v ↦ h (y, v)) (conditional y) ∧
        (∫ v, h (y, v) ∂conditional y) ≤ K := by
    filter_upwards [hCond, deletionExteriorMeasure_ae_partition_pos μc μU hFsplit
      (fun p ↦ hf₀ (split.symm p))] with y hy hyPos
    exact hy hyPos
  let hMean (y : {i // i ∉ U} → X) := ∫ v, h (y, v) ∂conditional y
  have hMeanInt : Integrable hMean ext :=
    (integrable_const K).mono_nonneg
      hMeas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ integral_nonneg (fun v ↦ h₀ (y, v)))
      (hBound.mono fun _ hh ↦ hh.2)
  have hJoint : Integrable h (ext ⊗ₘ conditional) := by
    refine (Measure.integrable_compProd_iff hMeas.aestronglyMeasurable).mpr ⟨hBound.mono fun _ hy ↦ hy.1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (h₀ _)]
    exact hMeanInt
  have hMapBase : MeasurePreserving split base (ext ⊗ₘ conditional) :=
    ⟨split.measurable, hBaseMap.symm⟩
  have hJointInv : MeasurePreserving split.symm (ext ⊗ₘ conditional) base :=
    hMapBase.symm split
  refine ⟨(hJointInv.integrable_comp_emb split.symm.measurableEmbedding (g := pair)).mp hJoint, ?_⟩
  change (∫ _, pair _ ∂base) ≤ K
  rw [← hJointInv.integral_comp' pair]
  change (∫ b, h b ∂ext ⊗ₘ conditional) ≤ K
  rw [Measure.integral_compProd hJoint]
  calc
    (∫ y, hMean y ∂ext) ≤ ∫ _y, K ∂ext :=
      integral_mono_ae hMeanInt (integrable_const K) (hBound.mono fun _ hy ↦ hy.2)
    _ = K := by simp

end
end BoseEinstein

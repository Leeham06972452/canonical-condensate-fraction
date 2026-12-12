import BoseEinstein.DeletionTransportSectionDisintegration
import BoseEinstein.DeletionTransportGibbsOverlapIntegrable

/-! # The mass of a single actual section tilt -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- A positive section tilt that is supported by the base section is a
probability-preserving replacement of the selected conditional law. Its
actual section likelihood is integrable and has mean one. -/
theorem deletionSectionLikelihood_integrable_mean_one
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I)
    {F G : (I → X) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf₀ : ∀ v, 0 ≤ F v) (hg₀ : ∀ v, 0 ≤ G v) (hInt : Integrable F (Measure.pi fun _ : I ↦ μ)) :
    let ν := Measure.pi (fun _ : {i // i ∉ S} ↦ μ)
    let μS := Measure.pi (fun _ : S ↦ μ)
    let μI := Measure.pi (fun _ : I ↦ μ)
    let split := splitConfinedGroups (fun _ : I ↦ X) S
    let f := F ∘ split.symm
    let g := G ∘ split.symm
    let ext := deletionExteriorMeasure ν μS f
    let base := μI.withDensity (fun w ↦ ENNReal.ofReal (deletionNormalizedDensity μI F w))
    let R := deletionSectionLikelihood (fun _ : I ↦ μ) S F G
    IsProbabilityMeasure base →
    (∀ᵐ y ∂ext, 0 < ∫ v, g (y, v) ∂μS) →
    (∀ᵐ y ∂ext, ∀ᵐ v ∂μS, f (y, v) = 0 → g (y, v) = 0) →
    Integrable R base ∧ (∫ u, R u ∂base) = 1 := by
  intro ν μS μI split f g ext base R hBase hZ hSupp
  have hMap := deletionSectionLikelihood_withDensity_map_split (fun _ : I ↦ μ) S
    hF hG hf₀ hInt hZ hSupp
  have hBaseMap : base.map split = ext ⊗ₘ deletionExteriorConditional μS f :=
    (deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups S (fun _ : I ↦ μ) hF hf₀ hInt).symm
  have hExtMap :
      ext = (base.map split).map Prod.fst := by
    rw [hBaseMap]
    have hf : Measurable f := hF.comp split.symm.measurable
    have hf₀' (p) : 0 ≤ f p := hf₀ (split.symm p)
    exact (deletionExteriorMeasure_compProd_map_fst ν μS hf hf₀'
      (deletionExteriorMeasure_ae_partition_pos ν μS hf hf₀')).symm
  have hTiltExtMap : ((ext ⊗ₘ deletionExteriorConditional μS g).map Prod.fst) = ext :=
    deletionExteriorMeasure_compProd_map_fst ν μS (hG.comp split.symm.measurable)
      (fun p ↦ hg₀ (split.symm p)) hZ
  let tilt := base.withDensity (fun u ↦ ENNReal.ofReal (R u))
  have hTilt : tilt.map split = ext ⊗ₘ deletionExteriorConditional μS g := hMap
  have hTiltMass : tilt Set.univ = 1 := by
    have h : (tilt.map split).map Prod.fst = (base.map split).map Prod.fst := by
      rw [hTilt, hTiltExtMap, hExtMap]
    have hUniv := congrArg (fun m ↦ m Set.univ) h
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.map_apply split.measurable MeasurableSet.univ] at hUniv
    exact hUniv.trans hBase.measure_univ
  have : IsProbabilityMeasure tilt := ⟨hTiltMass⟩
  have hMeas : Measurable R :=
    ((measurable_deletionSectionPartition _ S hF).div
      (measurable_deletionSectionPartition _ S hG)).mul (hG.div hF)
  have hR₀ (u : I → X) : 0 ≤ R u :=
    mul_nonneg (div_nonneg (integral_nonneg fun v ↦ hf₀ (deletionSectionUpdate S u v))
      (integral_nonneg fun v ↦ hg₀ (deletionSectionUpdate S u v))) (div_nonneg (hg₀ u) (hf₀ u))
  have hOne : Integrable (fun _ : I → X ↦ (1 : ℝ)) tilt := integrable_const _
  have hMeasDensity : Measurable (fun u ↦ ENNReal.ofReal (R u)) := hMeas.ennreal_ofReal
  have hDensityFinite : ∀ᵐ u ∂base, ENNReal.ofReal (R u) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' (E := ℝ) hMeasDensity hDensityFinite
    (g := fun _ ↦ (1 : ℝ))).mp hOne
  have hMean := integral_withDensity_eq_integral_toReal_smul hMeasDensity hDensityFinite
    (fun _ ↦ (1 : ℝ))
  simp only [ENNReal.toReal_ofReal (hR₀ _), smul_eq_mul, mul_one] at hi hMean
  exact ⟨hi, hMean.symm.trans (by change (∫ _u, (1 : ℝ) ∂tilt) = 1; simp)⟩

end
end BoseEinstein

import BoseEinstein.DeletionTransportExteriorConditionalCoordinates
import BoseEinstein.DeletionTransportSectionProducts

/-!
# The section likelihood is the density for conditional resampling

The section ratios used in the finite Gibbs overlap describe changes of
measure by replacing the selected conditional kernel, with the exterior
marginal held fixed.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

private theorem map_withDensity_twice_comp_of_preserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {e : α → β}
    (he : MeasurePreserving e μ ν) {d r : β → ℝ≥0∞} (hd : Measurable d) (hr : Measurable r) :
    ((μ.withDensity (d ∘ e)).withDensity (r ∘ e)).map e =
      (ν.withDensity d).withDensity r := by
  rw [← withDensity_mul μ (hd.comp he.measurable) (hr.comp he.measurable), ← withDensity_mul ν hd hr]
  change (μ.withDensity ((d * r) ∘ e)).map e = ν.withDensity (d * r)
  exact map_withDensity_comp_of_preserving he (g := d * r) (hd.mul hr)

variable {J : Type*} [DecidableEq J] {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]

private theorem deletionSectionUpdate_eq_split_symm (S : Finset J) (u : (j : J) → Ω j)
    (v : (j : S) → Ω j) :
    deletionSectionUpdate S u v = (splitConfinedGroups Ω S).symm ((splitConfinedGroups Ω S u).1, v) := by
  funext j
  by_cases hj : j ∈ S <;> simp [deletionSectionUpdate, splitConfinedGroups, MeasurableEquiv.prodComm, hj]

theorem deletionSectionLikelihood_eq_exteriorLikelihood
    (μ : (j : J) → Measure (Ω j)) (S : Finset J) (F G : ((j : J) → Ω j) → ℝ)
    (u : (j : J) → Ω j) :
    deletionSectionLikelihood μ S F G u =
      deletionExteriorLikelihood (Measure.pi fun j : S ↦ μ j)
        (F ∘ (splitConfinedGroups Ω S).symm) (G ∘ (splitConfinedGroups Ω S).symm)
        (splitConfinedGroups Ω S u) := by
  simp only [deletionSectionLikelihood, deletionSectionPartition, deletionSectionUpdate_eq_split_symm,
    deletionExteriorLikelihood, deletionConditionalLikelihood, Function.comp_apply, Prod.eta,
    MeasurableEquiv.symm_apply_apply]

variable [Fintype J]

/-- In split coordinates, tilting by the section likelihood replaces just
the selected conditional kernel of the normalized Gibbs law. -/
theorem deletionSectionLikelihood_withDensity_map_split
    (μ : (j : J) → Measure (Ω j)) [∀ j, IsFiniteMeasure (μ j)] (S : Finset J)
    {F G : ((j : J) → Ω j) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ u, 0 ≤ F u) (hInt : Integrable F (Measure.pi μ)) :
    let ν := Measure.pi (fun j : {j // j ∉ S} ↦ μ j)
    let μS := Measure.pi (fun j : S ↦ μ j)
    let split := splitConfinedGroups Ω S
    let f := F ∘ split.symm
    let g := G ∘ split.symm
    (∀ᵐ y ∂deletionExteriorMeasure ν μS f, 0 < ∫ v, g (y, v) ∂μS) →
    (∀ᵐ y ∂deletionExteriorMeasure ν μS f, ∀ᵐ v ∂μS, f (y, v) = 0 → g (y, v) = 0) →
    (((Measure.pi μ).withDensity (fun u ↦ ENNReal.ofReal
      (deletionNormalizedDensity (Measure.pi μ) F u))).withDensity
        (fun u ↦ ENNReal.ofReal (deletionSectionLikelihood μ S F G u))).map split =
      (deletionExteriorMeasure ν μS f) ⊗ₘ (deletionExteriorConditional μS g) := by
  intro ν μS split f g hZ hSupp
  have hSplit : MeasurePreserving split (Measure.pi μ) (ν.prod μS) :=
    measurePreserving_splitConfinedGroups S μ
  have hf : Measurable f := hF.comp split.symm.measurable
  have hg : Measurable g := hG.comp split.symm.measurable
  have hInt' : Integrable f (ν.prod μS) := (hSplit.symm split).integrable_comp_of_integrable hInt
  have hMass : (∫ p, f p ∂(ν.prod μS)) = ∫ u, F u ∂Measure.pi μ :=
    (hSplit.symm split).integral_comp' F
  rw [deletionExteriorMeasure_compProd_tilt_eq ν μS hf hg (fun p ↦ hF₀ (split.symm p)) hInt' hZ hSupp]
  let d p := ENNReal.ofReal (deletionNormalizedDensity (ν.prod μS) f p)
  let r p := ENNReal.ofReal (deletionExteriorLikelihood μS f g p)
  have hd : Measurable d := (hf.div_const _).ennreal_ofReal
  have hfZ : Measurable (fun y ↦ ∫ v, f (y, v) ∂μS) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hgZ : Measurable (fun y ↦ ∫ v, g (y, v) ∂μS) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  have hr : Measurable r := (((hfZ.div hgZ).comp measurable_fst).mul (hg.div hf)).ennreal_ofReal
  have hdPull : d ∘ split = fun u ↦ ENNReal.ofReal (deletionNormalizedDensity (Measure.pi μ) F u) := by
    funext u
    simp only [d, Function.comp_apply, deletionNormalizedDensity, hMass]
    simp [f]
  have hrPull : r ∘ split = fun u ↦ ENNReal.ofReal (deletionSectionLikelihood μ S F G u) :=
    funext fun u ↦ congrArg ENNReal.ofReal (deletionSectionLikelihood_eq_exteriorLikelihood μ S F G u).symm
  have hMap := map_withDensity_twice_comp_of_preserving hSplit hd hr
  rw [hdPull, hrPull] at hMap
  exact hMap

end
end BoseEinstein

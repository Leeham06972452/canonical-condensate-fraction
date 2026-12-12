import BoseEinstein.DeletionTransportExteriorConditional
import BoseEinstein.DeletionTransportSeparatedGibbs
import BoseEinstein.HalfPeriodBranchMarginal
import BoseEinstein.VacancyGroupProductCoordinates

/-!
# Exterior conditioning in label and block coordinates

Splitting the reference product into exterior and selected labels gives the
coordinates for disintegration. After deleting cross-block edges, the
resulting section kernel is the product of the Gibbs laws on the blocks.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

/-- On a fixed set of selected labels, splitting the original Gibbs measure
into exterior and selected positions yields its exact kernel disintegration. -/
theorem deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups
    {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (S : Finset I) (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    {f : (I → X) → ℝ} (hf : Measurable f) (hf₀ : ∀ u, 0 ≤ f u)
    (hInt : Integrable f (Measure.pi μ)) :
    let ν := Measure.pi (fun i : {i // i ∉ S} ↦ μ i)
    let μS := Measure.pi (fun i : {i // i ∈ S} ↦ μ i)
    let split := splitConfinedGroups (fun _ ↦ X) S
    (deletionExteriorMeasure ν μS (f ∘ split.symm)) ⊗ₘ
        (deletionExteriorConditional μS (f ∘ split.symm)) =
      ((Measure.pi μ).withDensity (fun u ↦ ENNReal.ofReal
        (deletionNormalizedDensity (Measure.pi μ) f u))).map split := by
  intro ν μS split
  have hSplit : MeasurePreserving split (Measure.pi μ) (ν.prod μS) :=
    measurePreserving_splitConfinedGroups S μ
  have hInv := hSplit.symm split
  have hMeas : Measurable (f ∘ split.symm) := hf.comp split.symm.measurable
  rw [deletionExteriorMeasure_compProd ν μS hMeas (fun p ↦ hf₀ (split.symm p))
    (hInv.integrable_comp_of_integrable hInt)]
  let d p := ENNReal.ofReal (deletionNormalizedDensity (ν.prod μS) (f ∘ split.symm) p)
  have hd : Measurable d := (hMeas.div_const _).ennreal_ofReal
  have hPart : (∫ p, (f ∘ split.symm) p ∂(ν.prod μS)) = ∫ u, f u ∂(Measure.pi μ) :=
    hInv.integral_comp' f
  have hPull : d ∘ split = fun u ↦ ENNReal.ofReal
      (deletionNormalizedDensity (Measure.pi μ) f u) := by
    funext u
    simp [d, deletionNormalizedDensity, ← hPart]
  rw [← hPull]
  exact (map_withDensity_comp_of_preserving hSplit hd).symm

variable {J X Y : Type*} {V : J → Type*}
  [Fintype J] [∀ j, Fintype (V j)] [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint measurability of the Gibbs weight after the fixed exterior exclusions
have been included in the individual weights. -/
theorem measurable_deletionSeparatedGibbsWeight_exterior
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : Y → (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a, Measurable (fun p : Y × X ↦ f p.1 j a p.2))
    (hH : Measurable (Function.uncurry H)) :
    Measurable (fun p : Y × ((j : J) → V j → X) ↦ deletionSeparatedGibbsWeight E (f p.1) H p.2) := by
  have hCoord (a : Σ j, V j) :
      Measurable (fun p : Y × ((j : J) → V j → X) ↦ p.2 a.1 a.2) :=
    (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp measurable_snd)
  unfold deletionSeparatedGibbsWeight
  exact (Finset.measurable_prod _ (fun a _ ↦ (hf a.1 a.2).comp
    (measurable_fst.prodMk (hCoord a)))).mul (Finset.measurable_prod _ (fun e _ ↦
    hH.comp ((hCoord e.1).prodMk (hCoord e.2))))

/-- In the enlarged graph, the conditional kernel at each exterior value has
exactly the product of the separately normalized block laws. -/
theorem deletionExteriorConditional_separated_eq_pi
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : Y → (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a, Measurable (fun p : Y × X ↦ f p.1 j a p.2))
    (hH : Measurable (Function.uncurry H)) (y : Y)
    (hInt : ∀ j, Integrable (deletionGibbsBlockWeight E (f y) H j) (μ j))
    (hNonneg : ∀ j u, 0 ≤ deletionGibbsBlockWeight E (f y) H j u) :
    deletionExteriorConditional (Measure.pi μ)
      (fun p : Y × ((j : J) → V j → X) ↦ deletionSeparatedGibbsWeight E (f p.1) H p.2) y =
        Measure.pi (deletionGibbsBlockMeasure μ E (f y) H) := by
  rw [deletionExteriorConditional_apply _ (measurable_deletionSeparatedGibbsWeight_exterior E f H hf hH)]
  exact deletionSeparatedGibbs_measure_eq_pi μ E (f y) H hInt hNonneg

end
end BoseEinstein

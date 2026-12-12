import BoseEinstein.DeletionTransportLabelSectionLikelihood
import BoseEinstein.DeletionTransportRouteDeletion

/-! # Pair overlap under the actual conditional position law -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {A X : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace X]

/-- At a fixed exterior with positive conditional partition, the expectation
of the two original section likelihoods is exactly the Gibbs overlap on
the exclusive and common blocks of their selected union. -/
theorem deletionSectionLikelihood_pair_conditional_gibbsOverlap
    (μ : Measure X) [SigmaFinite μ] (S₁ S₂ : Finset A)
    (bad : X → X → Prop) [DecidableRel bad]
    (f g₁ g₂ : A → X → ℝ)
    (h₁ : ∀ i ∉ S₁, g₁ i = f i) (h₂ : ∀ i ∉ S₂, g₂ i = f i)
    (hMeas : Measurable (deletionCompleteGibbsWeight bad f))
    (hf₀ : ∀ u, 0 ≤ deletionCompleteGibbsWeight bad f u)
    (y : {i // i ∉ S₁ ∪ S₂} → X)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) (p q₁ q₂ : ↥(S₁ ∪ S₂) → X → ℝ)
    (hWeight : ∀ v,
      deletionRetainedPositionWeight (S₁ ∪ S₂) bad f (y, v) =
        deletionPositionGibbsWeight E p (fun x z ↦ if bad x z then 0 else 1) v)
    (hWeight₁ : ∀ v,
      deletionRetainedPositionWeight (S₁ ∪ S₂) bad g₁ (y, v) =
        deletionPositionGibbsWeight E q₁ (fun x z ↦ if bad x z then 0 else 1) v)
    (hWeight₂ : ∀ v,
      deletionRetainedPositionWeight (S₁ ∪ S₂) bad g₂ (y, v) =
        deletionPositionGibbsWeight E q₂ (fun x z ↦ if bad x z then 0 else 1) v) :
    let U := S₁ ∪ S₂
    let split := splitConfinedGroups (fun _ : A ↦ X) U
    let F := deletionCompleteGibbsWeight bad f
    let G₁ := deletionCompleteGibbsWeight bad g₁
    let G₂ := deletionCompleteGibbsWeight bad g₂
    let μU := Measure.pi (fun _ : U ↦ μ)
    let μB := fun j ↦ Measure.pi (fun _ : DeletionBlockLabels S₁ S₂ j ↦ μ)
    let weight (w : U → X → ℝ) :=
      deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
        (fun b a ↦ w (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩))
        (fun x z ↦ if bad x z then (0 : ℝ) else 1)
    let pair := fun v ↦ deletionSectionLikelihood (fun _ : A ↦ μ) S₁ F G₁ (split.symm (y, v)) *
      deletionSectionLikelihood (fun _ : A ↦ μ) S₂ F G₂ (split.symm (y, v))
    let conditional := deletionExteriorConditional μU (F ∘ split.symm) y
    let overlap := deletionGibbsOverlapIntegrand μB
      (deletionSelectedBlocks S₁ S₂ false) (deletionSelectedBlocks S₁ S₂ true)
      (weight p) (weight q₁) (weight q₂)
    0 < (∫ v, F (split.symm (y, v)) ∂μU) →
    ((∫ v, pair v ∂conditional) = ∫ u, overlap u ∂Measure.pi μB) ∧
      (Integrable pair conditional ↔ Integrable overlap (Measure.pi μB)) := by
  intro U split F G₁ G₂ μU μB weight pair conditional overlap hZ
  let H (x z : X) := if bad x z then (0 : ℝ) else 1
  let c := deletionCompleteGibbsWeight bad (fun i : {i // i ∉ U} ↦ f i) y
  let e := deletionLabelBlockCoordinates S₁ S₂ X
  have hMap : MeasurePreserving e μU (Measure.pi μB) :=
    measurePreserving_deletionLabelBlockCoordinates S₁ S₂ (fun _ ↦ μ)
  have hFactor (v : U → X) : F (split.symm (y, v)) = c * weight p (e v) := by
    have hFlat : weight p (e v) = deletionPositionGibbsWeight E p H v :=
      deletionGibbsWeight_labelBlockCoordinates S₁ S₂ E p H v
    rw [hFlat, ← hWeight]
    exact deletionPositionGibbsWeight_split_retained U bad f y v
  have hMass : (∫ v, F (split.symm (y, v)) ∂μU) =
      c * ∫ u, weight p u ∂Measure.pi μB := by
    simp only [hFactor, integral_const_mul]
    rw [hMap.integral_comp' (weight p)]
  have hc := (mul_ne_zero_iff.mp (hMass ▸ hZ.ne')).1
  have hNorm (v : U → X) :
      deletionNormalizedDensity μU (fun w ↦ F (split.symm (y, w))) v =
        deletionNormalizedDensity (Measure.pi μB) (weight p) (e v) := by
    dsimp only [deletionNormalizedDensity]
    rw [hMass, hFactor, mul_div_mul_left _ _ hc]
  have hLik (second : Bool) (g : A → X → ℝ) (q : U → X → ℝ)
      (hOutside : ∀ i ∉ U, g i = f i)
      (hW : ∀ v, deletionRetainedPositionWeight U bad g (y, v) =
        deletionPositionGibbsWeight E q H v)
      (v : U → X) (hv : F (split.symm (y, v)) ≠ 0) :
      deletionSectionLikelihood (fun _ : A ↦ μ) (if second then S₂ else S₁)
        F (deletionCompleteGibbsWeight bad g) (split.symm (y, v)) =
      deletionSectionLikelihood μB (deletionSelectedBlocks S₁ S₂ second)
        (weight p) (weight q) (e v) := by
    have hSub : (if second then S₂ else S₁) ⊆ U := by
      cases second
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    calc
      _ = deletionSectionLikelihood (fun _ : U ↦ μ)
          (deletionLabelsIn U (if second then S₂ else S₁))
          (fun w ↦ deletionRetainedPositionWeight U bad f (y, w))
          (fun w ↦ deletionRetainedPositionWeight U bad g (y, w)) v :=
        deletionSectionLikelihood_split_retained μ U _ hSub bad f g hOutside y v hv
      _ = _ := by
        have hFlatF : (fun w ↦ deletionRetainedPositionWeight U bad f (y, w)) =
            deletionPositionGibbsWeight E p H := funext hWeight
        have hFlatG : (fun w ↦ deletionRetainedPositionWeight U bad g (y, w)) =
            deletionPositionGibbsWeight E q H := funext hW
        rw [hFlatF, hFlatG]
        exact (deletionSectionLikelihood_labelBlockCoordinates μ S₁ S₂ second E p q H v).symm
  let density (v : U → X) :=
    ENNReal.ofReal (deletionNormalizedDensity μU (fun w ↦ F (split.symm (y, w))) v)
  have hMeasSection : Measurable density :=
    ((hMeas.comp (split.symm.measurable.comp
      (measurable_const.prodMk measurable_id))).div_const _).ennreal_ofReal
  have hDensity : conditional = μU.withDensity density :=
    deletionExteriorConditional_apply μU (hMeas.comp split.symm.measurable) y
  have hDensityFinite : ∀ᵐ v ∂μU, density v < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hAt (v : U → X) : (density v).toReal • pair v = overlap (e v) := by
    simp only [density, pair, overlap, deletionGibbsOverlapIntegrand]
    have hn : 0 ≤ deletionNormalizedDensity μU (fun w ↦ F (split.symm (y, w))) v :=
      div_nonneg (hf₀ _) (integral_nonneg fun w ↦ hf₀ (split.symm (y, w)))
    rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
    by_cases hv : F (split.symm (y, v)) = 0
    · rw [← hNorm]
      simp [deletionNormalizedDensity, hv]
    · have hLeft : deletionSectionLikelihood (fun _ : A ↦ μ) S₁ F G₁ (split.symm (y, v)) =
          deletionSectionLikelihood μB (deletionSelectedBlocks S₁ S₂ false)
            (weight p) (weight q₁) (e v) :=
        hLik false g₁ q₁ (fun i hi ↦ h₁ i (fun h ↦ hi (Finset.mem_union_left _ h))) hWeight₁ v hv
      have hRight : deletionSectionLikelihood (fun _ : A ↦ μ) S₂ F G₂ (split.symm (y, v)) =
          deletionSectionLikelihood μB (deletionSelectedBlocks S₁ S₂ true)
            (weight p) (weight q₂) (e v) :=
        hLik true g₂ q₂ (fun i hi ↦ h₂ i (fun h ↦ hi (Finset.mem_union_right _ h))) hWeight₂ v hv
      rw [hNorm, hLeft, hRight, mul_assoc]
  constructor
  · rw [hDensity, integral_withDensity_eq_integral_toReal_smul hMeasSection hDensityFinite pair]
    simp_rw [hAt]
    exact hMap.integral_comp' overlap
  · rw [hDensity, integrable_withDensity_iff_integrable_smul' (E := ℝ) hMeasSection hDensityFinite]
    simp_rw [hAt]
    exact hMap.integrable_comp_emb e.measurableEmbedding (g := overlap)

end
end BoseEinstein

import BoseEinstein.DeletionTransportRetainedRemainderLaw
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Ordered coordinates of the actual tilted Gibbs section -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {A X : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace X] {m : ℕ}

/-- The finite set of labels selected by a simple route. -/
abbrev deletionOrderedRouteSupport (mark : Fin (m + 1) ↪ A) : Finset A :=
  Finset.univ.map mark

/-- Every selected label is assigned its unique place on the route. -/
def deletionOrderedRouteLabels (mark : Fin (m + 1) ↪ A) :
    Fin (m + 1) ≃ ↥(deletionOrderedRouteSupport mark) :=
  Equiv.ofBijective (fun i ↦ ⟨mark i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h ↦ mark.injective (congrArg Subtype.val h), fun a ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp a.property
      exact ⟨i, Subtype.ext hi⟩⟩

omit [Fintype A] [DecidableEq A] [MeasurableSpace X] in
@[simp] theorem deletionOrderedRouteLabels_val (mark : Fin (m + 1) ↪ A) (i : Fin (m + 1)) :
    (deletionOrderedRouteLabels mark i : A) = mark i := rfl

/-- Reindex the selected array by the route order. -/
def deletionOrderedRouteCoordinates (mark : Fin (m + 1) ↪ A) (X : Type*) [MeasurableSpace X] :
    (↥(deletionOrderedRouteSupport mark) → X) ≃ᵐ (Fin (m + 1) → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ X) (deletionOrderedRouteLabels mark).symm

omit [Fintype A] [DecidableEq A] in
@[simp] theorem deletionOrderedRouteCoordinates_apply (mark : Fin (m + 1) ↪ A)
    (u : ↥(deletionOrderedRouteSupport mark) → X) (i : Fin (m + 1)) :
    deletionOrderedRouteCoordinates mark X u i = u (deletionOrderedRouteLabels mark i) := by
  simp only [deletionOrderedRouteCoordinates, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]

/-- Expose every unselected position and read the selected coordinates
in route order. -/
def deletionOrderedRouteSplit (mark : Fin (m + 1) ↪ A) (X : Type*) [MeasurableSpace X] :
    (A → X) ≃ᵐ (({a // a ∉ deletionOrderedRouteSupport mark} → X) × (Fin (m + 1) → X)) :=
  (splitConfinedGroups (fun _ : A ↦ X) (deletionOrderedRouteSupport mark)).trans
    ((MeasurableEquiv.refl _).prodCongr (deletionOrderedRouteCoordinates mark X))

omit [Fintype A] [DecidableEq A] in
theorem measurePreserving_deletionOrderedRouteCoordinates (μ : Measure X) [SigmaFinite μ]
    (mark : Fin (m + 1) ↪ A) :
    MeasurePreserving (deletionOrderedRouteCoordinates mark X)
      (Measure.pi fun _ : ↥(deletionOrderedRouteSupport mark) ↦ μ)
      (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
  measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ μ) (deletionOrderedRouteLabels mark).symm

omit [Fintype A] in
theorem deletionOrderedRouteSplit_symm_mark (mark : Fin (m + 1) ↪ A)
    (y : {a // a ∉ deletionOrderedRouteSupport mark} → X) (z : Fin (m + 1) → X) (i : Fin (m + 1)) :
    (deletionOrderedRouteSplit mark X).symm (y, z) (mark i) = z i := by
  classical
  let S := deletionOrderedRouteSupport mark
  let e := deletionOrderedRouteCoordinates mark X
  have hIn : mark i ∈ S := (deletionOrderedRouteLabels mark i).property
  have h (w : S → X) :
      (splitConfinedGroups (fun _ : A ↦ X) S).symm (y, w) (mark i) =
        w (deletionOrderedRouteLabels mark i) := by
    simp [splitConfinedGroups, MeasurableEquiv.prodComm, hIn]
    rfl
  change (splitConfinedGroups (fun _ : A ↦ X) S).symm (y, e.symm z) (mark i) = z i
  rw [h, ← deletionOrderedRouteCoordinates_apply mark (e.symm z) i]
  exact congrFun (e.apply_symm_apply z) i

omit [Fintype A] in
theorem deletionOrderedRouteSplit_symm_exterior (mark : Fin (m + 1) ↪ A)
    (y : {a // a ∉ deletionOrderedRouteSupport mark} → X) (z : Fin (m + 1) → X)
    (a : {a // a ∉ deletionOrderedRouteSupport mark}) :
    (deletionOrderedRouteSplit mark X).symm (y, z) a = y a := by
  classical
  change (splitConfinedGroups (fun _ : A ↦ X) (deletionOrderedRouteSupport mark)).symm
    (y, (deletionOrderedRouteCoordinates mark X).symm z) a = y a
  simp [splitConfinedGroups, MeasurableEquiv.prodComm, a.property]

omit [MeasurableSpace X] in
private theorem deletionCompleteGibbsWeight_reindex {B : Type*} [Fintype B] [DecidableEq B]
    (e : B ≃ A) (bad : X → X → Prop) [DecidableRel bad] (f : A → X → ℝ) (w : A → X) :
    deletionCompleteGibbsWeight bad f w =
      deletionCompleteGibbsWeight bad (fun i ↦ f (e i)) (w ∘ e) := by
  classical
  simp only [deletionCompleteGibbsWeight_eq_indicator, Function.comp_apply]
  have hSep :
      (∀ i j, i ≠ j → ¬bad (w i) (w j)) ↔
        (∀ i j, i ≠ j → ¬bad (w (e i)) (w (e j))) := by
    constructor
    · exact fun h i j hij ↦ h _ _ (fun he ↦ hij (e.injective he))
    · intro h i j hij
      simpa using h (e.symm i) (e.symm j) (fun he ↦ hij (e.symm.injective he))
  by_cases h : ∀ i j, i ≠ j → ¬bad (w i) (w j)
  · rw [ite_eq_left h, ite_eq_left (hSep.mp h)]
    exact (e.prod_comp (fun i ↦ f i (w i))).symm
  · rw [ite_eq_right h, ite_eq_right (fun hb ↦ h (hSep.mpr hb))]

/-- At a fixed outside array, the full Gibbs weight is the fixed outside
factor times the route Gibbs weight in its ordered coordinates. -/
theorem deletionCompleteGibbsWeight_orderedRouteSplit
    (mark : Fin (m + 1) ↪ A) (bad : X → X → Prop) [DecidableRel bad]
    (f : A → X → ℝ) (y : {a // a ∉ deletionOrderedRouteSupport mark} → X)
    (z : Fin (m + 1) → X) :
    let S := deletionOrderedRouteSupport mark
    deletionCompleteGibbsWeight bad f ((deletionOrderedRouteSplit mark X).symm (y, z)) =
      deletionCompleteGibbsWeight bad (fun i : {a // a ∉ S} ↦ f i) y *
        deletionCompleteGibbsWeight bad
          (fun i ↦ (deletionRetainedPositionMask S bad y).indicator (f (mark i))) z := by
  intro S
  let e := deletionOrderedRouteCoordinates mark X
  change deletionCompleteGibbsWeight bad f
    ((splitConfinedGroups (fun _ : A ↦ X) S).symm (y, e.symm z)) = _
  have hSplit := deletionPositionGibbsWeight_split_retained S bad f y (e.symm z)
  change deletionCompleteGibbsWeight bad f
    ((splitConfinedGroups (fun _ : A ↦ X) S).symm (y, e.symm z)) =
      deletionCompleteGibbsWeight bad (fun i : {a // a ∉ S} ↦ f i) y *
        deletionRetainedPositionWeight S bad f (y, e.symm z) at hSplit
  rw [hSplit]
  change _ * deletionCompleteGibbsWeight bad (deletionRetainedPositionUnary S bad f y) (e.symm z) = _
  rw [deletionCompleteGibbsWeight_reindex (deletionOrderedRouteLabels mark)]
  have hz : (e.symm z) ∘ deletionOrderedRouteLabels mark = z := by
    funext i
    rw [Function.comp_apply, ← deletionOrderedRouteCoordinates_apply mark (e.symm z) i]
    exact congrFun (e.apply_symm_apply z) i
  rw [hz]
  rfl

/-- The exact density tilt with selected labels (S) gives the physical
ordered route conditional kernel. The common outside marginal is preserved. -/
theorem deletionSectionLikelihood_map_orderedRoute
    (μ : Measure X) [IsFiniteMeasure μ] (mark : Fin (m + 1) ↪ A)
    (bad : X → X → Prop) [DecidableRel bad]
    (f g : A → X → ℝ)
    (hF : Measurable (deletionCompleteGibbsWeight bad f))
    (hG : Measurable (deletionCompleteGibbsWeight bad g))
    (hf₀ : ∀ u, 0 ≤ deletionCompleteGibbsWeight bad f u)
    (hInt : Integrable (deletionCompleteGibbsWeight bad f) (Measure.pi fun _ : A ↦ μ)) :
    let S := deletionOrderedRouteSupport mark
    let μC := Measure.pi (fun _ : {a // a ∉ S} ↦ μ)
    let μS := Measure.pi (fun _ : S ↦ μ)
    let μA := Measure.pi (fun _ : A ↦ μ)
    let ρ := Measure.pi (fun _ : Fin (m + 1) ↦ μ)
    let split := splitConfinedGroups (fun _ : A ↦ X) S
    let F := deletionCompleteGibbsWeight bad f
    let G := deletionCompleteGibbsWeight bad g
    let ext := deletionExteriorMeasure μC μS (F ∘ split.symm)
    let base := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F u))
    let R := deletionSectionLikelihood (fun _ : A ↦ μ) S F G
    let orderedWeight := fun p : ({a // a ∉ S} → X) × (Fin (m + 1) → X) ↦
      deletionCompleteGibbsWeight bad
        (fun i ↦ (deletionRetainedPositionMask S bad p.1).indicator (g (mark i))) p.2
    Measurable orderedWeight →
    (∀ᵐ y ∂ext, 0 < ∫ v, G (split.symm (y, v)) ∂μS) →
    (∀ᵐ y ∂ext, ∀ᵐ v ∂μS, F (split.symm (y, v)) = 0 → G (split.symm (y, v)) = 0) →
    (base.withDensity (fun u ↦ ENNReal.ofReal (R u))).map (deletionOrderedRouteSplit mark X) =
      ext ⊗ₘ deletionExteriorConditional ρ orderedWeight := by
  intro S μC μS μA ρ split F G ext base R orderedWeight hOW hGPos hSupp
  let e := deletionOrderedRouteCoordinates mark X
  have hE : MeasurePreserving e μS ρ := measurePreserving_deletionOrderedRouteCoordinates μ mark
  have hSplit := deletionSectionLikelihood_withDensity_map_split (fun _ : A ↦ μ) S hF hG hf₀ hInt hGPos hSupp
  change (base.withDensity (fun u ↦ ENNReal.ofReal (R u))).map split =
    ext ⊗ₘ deletionExteriorConditional μS (G ∘ split.symm) at hSplit
  have hExt : SFinite ext := by
    unfold ext deletionExteriorMeasure
    infer_instance
  have hMap : Measurable (Prod.map id (e : (S → X) → Fin (m + 1) → X) :
      (({a // a ∉ S} → X) × (S → X)) → _) := measurable_id.prodMap e.measurable
  change (base.withDensity (fun u ↦ ENNReal.ofReal (R u))).map (Prod.map id e ∘ split) = _
  rw [← Measure.map_map hMap split.measurable, hSplit, ← Measure.compProd_map e.measurable]
  apply Measure.compProd_congr
  filter_upwards [hGPos] with y hy
  rw [Kernel.map_apply _ e.measurable, deletionExteriorConditional_apply μS (hG.comp split.symm.measurable),
    deletionExteriorConditional_apply ρ hOW]
  let c := deletionCompleteGibbsWeight bad (fun i : {a // a ∉ S} ↦ g i) y
  have hFactor (v : S → X) : G (split.symm (y, v)) = c * orderedWeight (y, e v) := by
    have h := deletionCompleteGibbsWeight_orderedRouteSplit mark bad g y (e v)
    change G (split.symm (y, e.symm (e v))) = c * orderedWeight (y, e v) at h
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  have hIntegral : (∫ v, G (split.symm (y, v)) ∂μS) =
      c * ∫ z, orderedWeight (y, z) ∂ρ := by
    simp only [hFactor, integral_const_mul]
    exact congrArg (c * ·) (hE.integral_comp' (fun z ↦ orderedWeight (y, z)))
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp (hIntegral ▸ hy.ne')).1
  have hDensity : (fun v ↦ ENNReal.ofReal
      (deletionNormalizedDensity μS (fun w ↦ (G ∘ split.symm) (y, w)) v)) =
        (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity ρ (fun w ↦ orderedWeight (y, w)) z)) ∘ e := by
    funext v
    dsimp only [Function.comp_apply, deletionNormalizedDensity]
    rw [hIntegral, hFactor, mul_div_mul_left _ _ hc]
  rw [hDensity]
  apply map_withDensity_comp_of_preserving hE
  exact (((hOW.comp (measurable_const.prodMk measurable_id)).div_const _).ennreal_ofReal)

end
end BoseEinstein

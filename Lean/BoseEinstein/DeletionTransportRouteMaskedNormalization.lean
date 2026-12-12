import BoseEinstein.DeletionTransportActualRouteComparison

/-! # Absorbing the fixed mask into the route unaries -/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace X] {m : ℕ}

omit [MeasurableSpace X] in
private theorem deletionCompleteGibbsWeight_scale_unaries
    (bad : X → X → Prop) [DecidableRel bad] (c : A → ℝ) (f : A → X → ℝ) :
    deletionCompleteGibbsWeight bad (fun i x ↦ c i * f i x) =
      fun u ↦ (∏ i, c i) * deletionCompleteGibbsWeight bad f u := by
  funext u
  simp only [deletionCompleteGibbsWeight_eq_indicator]
  split
  · rw [Finset.prod_mul_distrib]
  · rw [mul_zero]

omit [Fintype A] [DecidableEq A] [MeasurableSpace X] in
private theorem deletionExtend_masked_scale {I : Type*} (e : I ↪ A)
    (mask : Set X) (f f' : A → X → ℝ) (g : I → X → ℝ) (c : A → ℝ)
    (hScale : ∀ a x, mask.indicator (f a) x = c a * f' a x)
    (hG : ∀ i, mask.indicator (g i) = g i) :
    let q := fun a ↦ @ite ℝ (a ∈ Set.range e) (Classical.propDecidable _) 1 (c a)
    (fun a ↦ mask.indicator (Function.extend e g f a)) =
      fun a x ↦ q a * Function.extend e g f' a x := by
  classical
  intro q
  funext a x
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ha
    simp only [e.injective.extend_apply, hG i, q, Set.mem_range_self, ite_true, one_mul]
  · simp only [Function.extend_apply' _ _ _ ha, q, ha, ite_false, hScale]

/-- Normalize each nonzero one-body mass after imposing the common frozen
and previously exposed exclusions. A common edge target is already
supported in that mask. Both actual section ratios and the base normalized
density then stay unchanged under the resulting unary rescalings. -/
theorem deletionRouteMaskedNormalization
    (μ : Measure X) (mark : Fin (m + 1) ↪ A) (bad : X → X → Prop) [DecidableRel bad]
    (mask : Set X) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (hMass : ∀ i, (∫ x, mask.indicator (f i) x ∂μ) ≠ 0)
    (hG : ∀ e, mask.indicator (g e) = g e) :
    let S := deletionOrderedRouteSupport mark
    let μA := Measure.pi (fun _ : A ↦ μ)
    let f' := fun i ↦ deletionNormalizedDensity μ (mask.indicator (f i))
    let F := deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (f i))
    let F' := deletionCompleteGibbsWeight bad f'
    let G₁ := deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (deletionRouteChange1 mark f g i))
    let G₂ := deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (deletionRouteChange2 mark f g i))
    let G₁' := deletionCompleteGibbsWeight bad (deletionRouteChange1 mark f' g)
    let G₂' := deletionCompleteGibbsWeight bad (deletionRouteChange2 mark f' g)
    deletionNormalizedDensity μA F = deletionNormalizedDensity μA F' ∧
      deletionSectionLikelihood (fun _ : A ↦ μ) S F G₁ =
        deletionSectionLikelihood (fun _ : A ↦ μ) S F' G₁' ∧
      deletionSectionLikelihood (fun _ : A ↦ μ) S F G₂ =
        deletionSectionLikelihood (fun _ : A ↦ μ) S F' G₂' := by
  classical
  intro S μA f' F F' G₁ G₂ G₁' G₂'
  let c i := ∫ x, mask.indicator (f i) x ∂μ
  have hScale (i : A) (x : X) : mask.indicator (f i) x = c i * f' i x := by
    change mask.indicator (f i) x = c i * (mask.indicator (f i) x / c i)
    rw [← mul_div_assoc, mul_comm (c i), mul_div_cancel_right₀ _ (hMass i)]
  let e₁ := (Fin.succEmb m).trans mark
  let e₂ := Fin.castSuccEmb.trans mark
  let q (e : Fin m ↪ A) := fun i ↦ @ite ℝ (i ∈ Set.range e) (Classical.propDecidable _) 1 (c i)
  have hQ (e : Fin m ↪ A) (i : A) : q e i ≠ 0 := by
    dsimp only [q]
    split
    · exact one_ne_zero
    · exact hMass i
  have hF : F = fun u ↦ (∏ i, c i) * F' u := by
    unfold F F'
    have heq : (fun i ↦ mask.indicator (f i)) = fun i x ↦ c i * f' i x := by
      funext i x
      exact hScale i x
    rw [heq, deletionCompleteGibbsWeight_scale_unaries]
  have hG₁ : G₁ = fun u ↦ (∏ i, q e₁ i) * G₁' u := by
    change deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (Function.extend e₁ g f i)) = _
    rw [deletionExtend_masked_scale e₁ mask f f' g c hScale hG,
      deletionCompleteGibbsWeight_scale_unaries]
    rfl
  have hG₂ : G₂ = fun u ↦ (∏ i, q e₂ i) * G₂' u := by
    change deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (Function.extend e₂ g f i)) = _
    rw [deletionExtend_masked_scale e₂ mask f f' g c hScale hG,
      deletionCompleteGibbsWeight_scale_unaries]
    rfl
  have hc : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hMass i
  have hq (e : Fin m ↪ A) : (∏ i, q e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQ e i
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact funext (deletionNormalizedDensity_const_mul μA F' hc)
  · rw [hF, hG₁]
    exact funext (deletionSectionLikelihood_const_mul _ S F' G₁' hc (hq e₁))
  · rw [hF, hG₂]
    exact funext (deletionSectionLikelihood_const_mul _ S F' G₂' hc (hq e₂))

end
end BoseEinstein

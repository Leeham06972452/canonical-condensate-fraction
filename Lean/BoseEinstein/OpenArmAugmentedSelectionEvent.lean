import BoseEinstein.OpenArmRandomExteriorExpansion

/-! # Integrating conditional selection bounds under the augmented law -/

namespace BoseEinstein.OpenArmEndpointModel

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Fintype V] [DecidableEq V]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- A measurable event in the augmented law is the integral of the sum of
its selection weights over the exposed exterior and endpoints. -/
theorem augmentedExteriorMeasure_apply_eq_lintegral
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (q : ℝ) (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (S : Set (Z × ((V → Bool) × (I → X)))) (hS : MeasurableSet S) :
    (augmentedExteriorMeasure m ν q base) S =
      ∫⁻ p, base p * ∑ s : V → Bool, if (p.1, s, p.2) ∈ S then
        ENNReal.ofReal ((m p.1).selectionWeight q s p.2) else 0 ∂ν := by
  classical
  let inject (s : V → Bool) (p : Z × (I → X)) := (p.1, s, p.2)
  let w (s : V → Bool) (p : Z × (I → X)) := base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2)
  let f (s : V → Bool) := (inject s ⁻¹' S).indicator (w s)
  have hIn (s : V → Bool) : Measurable (inject s) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hf (s : V → Bool) : Measurable (f s) :=
    (hBase.mul (hSel s).ennreal_ofReal).indicator (hS.preimage (hIn s))
  have hEach (s : V → Bool) : ((ν.withDensity (w s)).map (inject s)) S = ∫⁻ p, f s p ∂ν := by
    rw [Measure.map_apply (hIn s) hS, withDensity_apply _ (hS.preimage (hIn s)),
      ← lintegral_indicator (hS.preimage (hIn s))]
  rw [augmentedExteriorMeasure, Measure.finsetSum_apply]
  change (∑ s, ((ν.withDensity (w s)).map (inject s)) S) = _
  simp_rw [hEach]
  rw [← lintegral_finsetSum _ (fun s _ ↦ hf s)]
  refine lintegral_congr fun p ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    by_cases hs : inject s p ∈ S <;> simp [f, w, hs, inject] at hs ⊢

/-- A uniform conditional selection estimate bounds a measurable event in
the actual augmented law relative to the original closed marginal mass. -/
theorem augmentedExteriorMeasure_apply_le_of_selection_loss
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (q : ℝ) (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (S : Set (Z × ((V → Bool) × (I → X)))) (hS : MeasurableSet S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hNonneg : ∀ p, base p ≠ 0 → ∀ s, 0 ≤ (m p.1).selectionWeight q s p.2)
    (hPoint : ∀ p, base p ≠ 0 →
      (∑ s : V → Bool, if (p.1, s, p.2) ∈ S then (m p.1).selectionWeight q s p.2 else 0) ≤
        δ * (m p.1).interactionWeight p.2) :
    (augmentedExteriorMeasure m ν q base) S ≤ ENNReal.ofReal δ *
      (ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).interactionWeight p.2))) univ := by
  classical
  rw [augmentedExteriorMeasure_apply_eq_lintegral m ν q base hBase hSel S hS,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  by_cases hB : base p = 0
  · simp [hB]
  · let a (s : V → Bool) := if (p.1, s, p.2) ∈ S then (m p.1).selectionWeight q s p.2 else 0
    have hA (s : V → Bool) : 0 ≤ a s := ite_nonneg (hNonneg p hB s) le_rfl
    have hEq (s : V → Bool) : (if (p.1, s, p.2) ∈ S then
        ENNReal.ofReal ((m p.1).selectionWeight q s p.2) else 0) = ENNReal.ofReal (a s) := by
      by_cases hs : (p.1, s, p.2) ∈ S <;> simp [a, hs]
    simp_rw [hEq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hA s), mul_left_comm,
      ← ENNReal.ofReal_mul hδ]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPoint p hB))

end
end BoseEinstein.OpenArmEndpointModel

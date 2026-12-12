import BoseEinstein.CanonicalColdGramGraphFactorization

/-! # Exact marginal laws after observing each Gram component separately -/

namespace BoseEinstein.MarkedSegment.PartialMatching

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (M : PartialMatching ι)

omit [MeasurableSpace X] in
private theorem componentGramWeight_le (c : M.Components)
    {U : X × X → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ x, U x ≤ C) (z : M.ComponentVertices c → X) :
    M.componentGramWeight c U z ≤ (max 1 C) ^ (by classical exact Fintype.card (M.ComponentVertices c)) := by
  classical
  unfold componentGramWeight
  rw [← show (∏ _ : M.ComponentVertices c, max 1 C) = (max 1 C) ^ (Fintype.card (M.ComponentVertices c)) by
    simp only [Finset.prod_const, Finset.card_univ]]
  apply Finset.prod_le_prod
  intro i _
  unfold componentGramEdge
  cases M.componentNext c i with
  | none => exact le_max_left _ _
  | some j => exact (hC (z i, z j)).trans (le_max_right _ _)

private theorem finite_componentGramLaw (μ : Measure X) [IsFiniteMeasure μ] (c : M.Components)
    {U : X × X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C) :
    (by
      classical
      exact IsFiniteMeasure ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity (M.componentGramWeight c U))) := by
  classical
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono (M.componentGramWeight_le c hMax)).trans_lt ?_
  rw [lintegral_const]
  apply ENNReal.mul_lt_top
  · apply ENNReal.pow_lt_top
    exact max_lt (by simp) hC.lt_top
  · exact measure_lt_top _ _

set_option maxHeartbeats 1800000 in
/-- The exact joint readout of one measurable observation per
component is the independent product of the componentwise Gram
marginals. For a ring use the trivial observation. For a string use one
or both endpoints. -/
theorem map_gramLaw_componentObservations
    (μ : Measure X) [IsFiniteMeasure μ] {U : X × X → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hMax : ∀ x, U x ≤ C)
    {Y : M.Components → Type*} [∀ c, MeasurableSpace (Y c)]
    (f : ∀ c, (M.ComponentVertices c → X) → Y c) (hf : ∀ c, Measurable (f c)) :
    ((Measure.pi (fun _ : ι ↦ μ)).withDensity (fun x ↦ ∏ i, M.gramEdge U x i)).map
      (fun x c ↦ f c ((M.componentAssemble (X := X)).symm x c)) =
    (by
      classical
      letI := Fintype.ofFinite M.Components
      exact Measure.pi (fun c : M.Components ↦
        ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity (M.componentGramWeight c U)).map (f c))) := by
  classical
  let := Fintype.ofFinite M.Components
  let ν (c : M.Components) := Measure.pi (fun _ : M.ComponentVertices c ↦ μ)
  let νw (c : M.Components) := (ν c).withDensity (M.componentGramWeight c U)
  let : ∀ c, IsFiniteMeasure (νw c) := fun c ↦ M.finite_componentGramLaw μ c hC hMax
  let E := M.componentAssemble (X := X)
  let G (x : ι → X) := ∏ i, M.gramEdge U x i
  let W (z : ∀ c, M.ComponentVertices c → X) := ∏ c, M.componentGramWeight c U (z c)
  let F (z : ∀ c, M.ComponentVertices c → X) : ∀ c, Y c := fun c ↦ f c (z c)
  have hW : Measurable W := Finset.measurable_fun_prod _ fun c _ ↦
    (M.measurable_componentGramWeight c hU).comp (measurable_pi_apply c)
  have hF : Measurable F := Measurable.of_eval fun c ↦ (hf c).comp (measurable_pi_apply c)
  have hE := M.measurePreserving_componentAssemble μ
  have hG (z) : G (E z) = W z := M.prod_gramEdge_componentAssemble U z
  have hG' : G = W ∘ E.symm := by
    funext x
    rw [Function.comp_apply, ← hG (E.symm x), E.apply_symm_apply]
  change (((Measure.pi (fun _ : ι ↦ μ)).withDensity G).map (F ∘ E.symm)) =
    Measure.pi (fun c ↦ (νw c).map (f c))
  rw [← Measure.map_map hF E.symm.measurable, hG']
  have hMap : (((Measure.pi (fun _ : ι ↦ μ)).withDensity (W ∘ E.symm)).map E.symm) =
      (Measure.pi ν).withDensity W := by
    exact map_withDensity_comp_of_preserving (hE.symm E) hW
  rw [hMap, withDensity_depPi_prod ν (M.componentGramWeight · U) (fun c ↦ M.measurable_componentGramWeight c hU)]
  exact Measure.pi_map_pi (μ := νw) (f := f) (fun c ↦ (hf c).aemeasurable)

end
end BoseEinstein.MarkedSegment.PartialMatching

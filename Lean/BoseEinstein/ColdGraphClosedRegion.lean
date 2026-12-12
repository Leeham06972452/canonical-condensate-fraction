import BoseEinstein.ColdGraphEndpointSum
import BoseEinstein.CanonicalColdAdjointBathLaw

/-! # The physical closed components form the restricted ring permutation -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {m k : ℕ} (e : Fin k ↪ Fin (m + k))

/-- Components omitted by the ordered bath projection. -/
abbrev ColdGraphClosedComponents :=
  {c : (coldAdjointEmbeddingMatching m k e).Components //
    ¬ ∃ j : Fin m, (coldAdjointLeftBathComponents m k e j).val = c}

/-- Marked labels left after removing the ordered open strings. -/
abbrev ColdGraphClosedLabels := {i : Fin k // ¬ coldGraphOpenMark e i}

private theorem closedComponent_not_bath (c : ColdGraphClosedComponents e) (j : Fin m) :
    (coldAdjointEmbeddingMatching m k e).componentOf (Fin.castAdd k j) ≠ c.val :=
  fun h ↦ c.property ⟨j, h⟩

private theorem closedComponent_vertexIsMarked (c : ColdGraphClosedComponents e)
    (x : (coldAdjointEmbeddingMatching m k e).ComponentVertices c.val) :
    ∃ i : ColdGraphClosedLabels e, Fin.natAdd m i.val = x.val := by
  obtain ⟨x, hx⟩ := x
  revert hx
  refine Fin.addCases (m := m) (n := k) (fun j h ↦ ?_) (fun i h ↦ ?_) x
  · exact (closedComponent_not_bath e c j h).elim
  · refine ⟨⟨i, ?_⟩, rfl⟩
    rintro ⟨j, hj⟩
    exact closedComponent_not_bath e c j (hj.symm.trans h)

private abbrev ColdGraphClosedVertexIndex :=
  Σ c : ColdGraphClosedComponents e, (coldAdjointEmbeddingMatching m k e).ComponentVertices c.val

private def coldGraphClosedVertexLabel (p : ColdGraphClosedVertexIndex e) : Fin (m + k) := p.2.val

private theorem coldGraphClosedVertexLabel_injective : Function.Injective (coldGraphClosedVertexLabel e) := by
  rintro ⟨⟨c, hc⟩, ⟨x, hx⟩⟩ ⟨⟨d, hd⟩, ⟨y, hy⟩⟩ h
  change x = y at h
  subst y
  have he : c = d := hx.symm.trans hy
  subst d
  rfl

/-- The closed marked labels are exactly the disjoint physical vertex
labels of the omitted components. -/
def coldGraphClosedVertexCoordinates : ColdGraphClosedLabels e ≃ ColdGraphClosedVertexIndex e := by
  let M := coldAdjointEmbeddingMatching m k e
  let f (i : ColdGraphClosedLabels e) : ColdGraphClosedVertexIndex e :=
    ⟨⟨M.componentOf (Fin.natAdd m i.val), fun ⟨j, hj⟩ ↦ i.property ⟨j, hj.symm⟩⟩,
      ⟨Fin.natAdd m i.val, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    apply Subtype.ext
    exact Fin.natAdd_injective k m (congrArg (coldGraphClosedVertexLabel e) h)
  · rintro ⟨c, x⟩
    obtain ⟨i, hi⟩ := closedComponent_vertexIsMarked e c x
    exact ⟨i, coldGraphClosedVertexLabel_injective e hi⟩

@[simp] private theorem coldGraphClosedVertexCoordinates_label (i : ColdGraphClosedLabels e) :
    coldGraphClosedVertexLabel e (coldGraphClosedVertexCoordinates e i) = Fin.natAdd m i.val := rfl

set_option maxHeartbeats 1800000 in
/-- Integrating the restricted permutation on the closed marks gives
the product of the actual physical masses of the omitted components. -/
theorem lintegral_coldGraphClosedPermutation_eq_closedComponentMass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U) :
    (by
      classical
      exact ∫⁻ z : ColdGraphClosedLabels e → X, ∏ i, U (z i, z (coldGraphClosedPermutation e i))
        ∂Measure.pi (fun _ : ColdGraphClosedLabels e ↦ μ)) =
      (by
        classical
        let M := coldAdjointEmbeddingMatching m k e
        letI := Fintype.ofFinite (ColdGraphClosedComponents e)
        exact ∏ c : ColdGraphClosedComponents e,
          ((Measure.pi (fun _ : M.ComponentVertices c.val ↦ μ)).withDensity
            (M.componentGramWeight c.val U)) univ) := by
  classical
  let M := coldAdjointEmbeddingMatching m k e
  let C := ColdGraphClosedComponents e
  let J := ColdGraphClosedLabels e
  let := Fintype.ofFinite C
  let P (c : C) := M.ComponentVertices c.val
  let E := coldGraphClosedVertexCoordinates e
  let A := (MeasurableEquiv.piCongrLeft (fun _ : Σ c, P c ↦ X) E).trans
    (MeasurableEquiv.piCurry (fun (c : C) (_ : P c) ↦ X))
  let ν (c : C) := Measure.pi (fun _ : P c ↦ μ)
  let π := coldGraphClosedPermutation e
  have hA : MeasurePreserving A (Measure.pi (fun _ : J ↦ μ)) (Measure.pi ν) :=
    ((measurePreserving_piCurry_symm (κ := P) μ).symm
      (MeasurableEquiv.piCurry (fun (c : C) (_ : P c) ↦ X)).symm).comp
        (measurePreserving_piCongrLeft (fun _ : Σ c, P c ↦ μ) E)
  have hAE (z : J → X) (i : J) : A z (E i).1 (E i).2 = z i := by
    change Equiv.piCongrLeft (fun _ : Σ c, P c ↦ X) E z (E i) = z i
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  have hG (z : J → X) :
      (∏ i : J, U (z i, z (π i))) = ∏ c : C, M.componentGramWeight c.val U (A z c) := by
    rw [← E.symm.prod_comp (fun i : J ↦ U (z i, z (π i))), Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro c _
    unfold PartialMatching.componentGramWeight
    apply Finset.prod_congr rfl
    intro j _
    let i := E.symm ⟨c, j⟩
    have hi : E i = ⟨c, j⟩ := E.apply_symm_apply _
    have hj : Fin.natAdd m i.val = j.val := congrArg (coldGraphClosedVertexLabel e) hi
    have hNext : M.next j.val = some (Fin.natAdd m (π i).val) := by
      rw [← hj, coldAdjointEmbeddingMatching_mark, coldGraphClosedPermutation_apply]
    let q : P c := ⟨Fin.natAdd m (π i).val, (M.componentOf_eq_of_next hNext).symm.trans j.property⟩
    have hq : E (π i) = ⟨c, q⟩ := coldGraphClosedVertexLabel_injective e rfl
    have hX : A z c j = z i :=
      (congrArg (fun p : ColdGraphClosedVertexIndex e ↦ A z p.1 p.2) hi).symm.trans (hAE z i)
    have hY : A z c q = z (π i) :=
      (congrArg (fun p : ColdGraphClosedVertexIndex e ↦ A z p.1 p.2) hq).symm.trans (hAE z (π i))
    change U (z i, z (π i)) = M.componentGramEdge c.val U (A z c) j
    rw [PartialMatching.componentGramEdge, M.componentNext_some j hNext, hX]
    exact congrArg (fun x ↦ U (z i, x)) hY.symm
  calc
    _ = ∫⁻ z : J → X, (∏ c : C, M.componentGramWeight c.val U (A z c)) ∂Measure.pi (fun _ : J ↦ μ) :=
      lintegral_congr hG
    _ = ∫⁻ z : (∀ c : C, P c → X), (∏ c : C, M.componentGramWeight c.val U (z c)) ∂Measure.pi ν := by
      have hF : Measurable (fun z : (∀ c : C, P c → X) ↦ ∏ c : C, M.componentGramWeight c.val U (z c)) :=
        Finset.measurable_fun_prod _ fun c _ ↦
          (M.measurable_componentGramWeight c.val hU).comp (measurable_pi_apply c)
      exact hA.lintegral_comp hF
    _ = ∏ c : C, ∫⁻ z, M.componentGramWeight c.val U z ∂ν c :=
      lintegral_depFintype_prod ν (fun c ↦ M.componentGramWeight c.val U) (fun c ↦ M.measurable_componentGramWeight c.val hU)
    _ = _ := by
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ν]
      rfl

/-- A closed observation keeps the same total mass as the underlying
physical component, allowing the closed product to be read directly
from the endpoint marginal law. -/
theorem lintegral_coldGraphClosedPermutation_eq_observedMass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞} (hU : Measurable U) (d : X × X) :
    (by
      classical
      exact ∫⁻ z : ColdGraphClosedLabels e → X, ∏ i, U (z i, z (coldGraphClosedPermutation e i))
        ∂Measure.pi (fun _ : ColdGraphClosedLabels e ↦ μ)) =
      (by
        classical
        let M := coldAdjointEmbeddingMatching m k e
        letI := Fintype.ofFinite (ColdGraphClosedComponents e)
        exact ∏ c : ColdGraphClosedComponents e,
          (((Measure.pi (fun _ : M.ComponentVertices c.val ↦ μ)).withDensity
            (M.componentGramWeight c.val U)).map (M.gramBathObserve d c.val)) univ) := by
  classical
  let := Fintype.ofFinite (ColdGraphClosedComponents e)
  let M := coldAdjointEmbeddingMatching m k e
  refine (lintegral_coldGraphClosedPermutation_eq_closedComponentMass e μ hU).trans ?_
  apply Finset.prod_congr rfl
  intro c _
  rw [Measure.map_apply (M.measurable_gramBathObserve d c.val) MeasurableSet.univ, Set.preimage_univ]

end
end BoseEinstein.MarkedSegment

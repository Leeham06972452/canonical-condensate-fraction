import BoseEinstein.CanonicalColdAdjointBathLaw

/-! # Concrete ring, string, and isolated marginals of the Gram bath law -/

namespace BoseEinstein.MarkedSegment.PartialMatching

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι X : Type*} [Fintype ι] (M : PartialMatching ι) [MeasurableSpace X]

private theorem openComponent_eq_endpoints_of_orbit {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) :
    let c : M.OpenComponents := ⟨M.componentOf first, ⟨last, (Quotient.sound (Or.inl ⟨n, hpath⟩)).symm, hlast⟩⟩
    (M.openComponentFirst c).val = first ∧ (M.openComponentLast c).val = last := by
  intro c
  exact ⟨M.distinct_component_of_distinct_initials (M.openComponentFirst_initial c) hfirst
    (M.openComponentFirst c).property,
    M.distinct_component_of_distinct_terminals (M.openComponentLast_terminal c) hlast
    ((M.openComponentLast c).property.trans (Quotient.sound (Or.inl ⟨n, hpath⟩)))⟩

set_option maxHeartbeats 1700000 in
/-- A nontrivial open component contributes precisely the kernel power
between its recorded first and last positions. -/
theorem map_gramBathObserve_string (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞}
    (hU : Measurable U) (d : X × X) {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit (n + 1) first = some last) :
    (by
      classical
      let c := M.componentOf first
      exact ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity
        (M.componentGramWeight c U)).map (M.gramBathObserve d c)) =
      (μ.prod μ).withDensity (kernelPower μ U n) := by
  classical
  let c : M.OpenComponents := ⟨M.componentOf first,
    ⟨last, (Quotient.sound (Or.inl ⟨n + 1, hpath⟩)).symm, hlast⟩⟩
  let E := (M.stringComponentEquiv hfirst hlast hpath).trans (M.rootComponentVerticesEquiv first)
  have h0 : (E 0).val = first := rfl
  have hN : (E (Fin.last (n + 1))).val = last := by
    change M.orbitVertex first (n + 1) = last
    simp only [orbitVertex, hpath, Option.getD_some]
  have hEnds := M.openComponent_eq_endpoints_of_orbit hfirst hlast hpath
  have hObs (z : M.ComponentVertices c.val → X) :
      M.gramBathObserve d c.val z = (z (E 0), z (E (Fin.last (n + 1)))) := by
    rw [M.gramBathObserve_open]
    exact Prod.ext (congrArg z (Subtype.ext (hEnds.1.trans h0.symm)))
      (congrArg z (Subtype.ext (hEnds.2.trans hN.symm)))
  change (((Measure.pi (fun _ : M.ComponentVertices c.val ↦ μ)).withDensity
    (M.componentGramWeight c.val U)).map (M.gramBathObserve d c.val)) = _
  rw [funext hObs]
  exact M.map_componentGramWeight_string_endpoints μ hU hfirst hlast hpath

set_option maxHeartbeats 1600000 in
/-- A closed ring contributes its heat trace mass at the fixed
observation. The fixed value is not a bath coordinate. -/
theorem map_gramBathObserve_ring (μ : Measure X) [SigmaFinite μ] {U : X × X → ℝ≥0∞}
    (hU : Measurable U) (d : X × X) {root : ι} {n : ℕ}
    (hpath : M.orbit (n + 1) root = some root)
    (hmin : ∀ t, 0 < t → M.orbit t root = some root → n + 1 ≤ t)
    (hClosed : ¬ ∃ x, M.componentOf x = M.componentOf root ∧ M.next x = none) :
    (by
      classical
      let c := M.componentOf root
      exact ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity
        (M.componentGramWeight c U)).map (M.gramBathObserve d c)) =
      (∫⁻ x, kernelPower μ U n (x, x) ∂μ) • Measure.dirac d := by
  classical
  let c := M.componentOf root
  have hObs : M.gramBathObserve d c = fun (_ : M.ComponentVertices c → X) ↦ d := by
    funext z
    unfold gramBathObserve
    rw [dite_eq_right hClosed]
  change (((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity
    (M.componentGramWeight c U)).map (M.gramBathObserve d c)) = _
  rw [hObs, Measure.map_const, M.componentGramWeight_ring_mass μ hU hpath hmin]

set_option maxHeartbeats 1700000 in
/-- An isolated bath vertex contributes one volume coordinate, read
identically by both exterior waves. -/
theorem map_gramBathObserve_isolated (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞)
    (d : X × X) {root : ι} (hfirst : ∀ a, M.next a ≠ some root) (hlast : M.next root = none) :
    (by
      classical
      let c := M.componentOf root
      exact ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity
        (M.componentGramWeight c U)).map (M.gramBathObserve d c)) =
      μ.map (fun x ↦ (x, x)) := by
  classical
  let c : M.OpenComponents := ⟨M.componentOf root, ⟨root, rfl, hlast⟩⟩
  let hpath := M.orbit_zero root
  let E := (M.stringComponentEquiv hfirst hlast hpath).trans (M.rootComponentVerticesEquiv root)
  let A := MeasurableEquiv.piCongrLeft (fun _ : M.ComponentVertices c.val ↦ X) E
  have hA : MeasurePreserving A (Measure.pi (fun _ : Fin 1 ↦ μ))
      (Measure.pi (fun _ : M.ComponentVertices c.val ↦ μ)) := measurePreserving_piCongrLeft (fun _ ↦ μ) E
  have hW : M.componentGramWeight c.val U = (1 : (M.ComponentVertices c.val → X) → ℝ≥0∞) := by
    funext z
    rw [M.componentGramWeight_string U hfirst hlast hpath]
    exact Finset.prod_empty
  have hEnds := M.openComponent_eq_endpoints_of_orbit hfirst hlast hpath
  have hObs (z : Fin 1 → X) : M.gramBathObserve d c.val (A z) = (z 0, z 0) := by
    rw [M.gramBathObserve_open]
    have h₁ : M.openComponentFirst c = E 0 := Subtype.ext hEnds.1
    have h₂ : M.openComponentLast c = E 0 := Subtype.ext hEnds.2
    rw [h₁, h₂, show A z (E 0) = z 0 from Equiv.piCongrLeft_apply_apply _ _ _ _]
  have hDiag : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  change (((Measure.pi (fun _ : M.ComponentVertices c.val ↦ μ)).withDensity
      (M.componentGramWeight c.val U)).map (M.gramBathObserve d c.val)) = _
  rw [hW, withDensity_one, ← hA.map_eq,
    Measure.map_map (M.measurable_gramBathObserve d c.val) A.measurable]
  have hMap : M.gramBathObserve d c.val ∘ A = (fun x : X ↦ (x, x)) ∘ (fun z : Fin 1 → X ↦ z 0) :=
    funext hObs
  have hEval : MeasurePreserving (fun z : Fin 1 → X ↦ z 0) (Measure.pi (fun _ : Fin 1 ↦ μ)) μ :=
    measurePreserving_funUnique μ (Fin 1)
  rw [hMap, ← Measure.map_map hDiag (measurable_pi_apply 0), hEval.map_eq]

end
end BoseEinstein.MarkedSegment.PartialMatching

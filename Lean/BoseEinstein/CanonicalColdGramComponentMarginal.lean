import BoseEinstein.CanonicalColdGramObservationLaw
import BoseEinstein.CanonicalColdGramStringMarginal

/-! # The physical endpoint and mass laws of the matching components -/

namespace BoseEinstein.MarkedSegment.PartialMatching

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (M : PartialMatching ι)

set_option maxHeartbeats 1800000 in
/-- The first and last positions of a nontrivial string component have
the exact two-ended kernel-power density. -/
theorem map_componentGramWeight_string_endpoints (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit (n + 1) first = some last) :
    (by
      classical
      let c := M.componentOf first
      let E := (M.stringComponentEquiv hfirst hlast hpath).trans (M.rootComponentVerticesEquiv first)
      exact ((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity (M.componentGramWeight c U)).map
        (fun z ↦ (z (E 0), z (E (Fin.last (n + 1)))))) =
      (μ.prod μ).withDensity (kernelPower μ U n) := by
  classical
  let c := M.componentOf first
  let E := (M.stringComponentEquiv hfirst hlast hpath).trans (M.rootComponentVerticesEquiv first)
  let A := MeasurableEquiv.piCongrLeft (fun _ : M.ComponentVertices c ↦ X) E
  let G (z : Fin (n + 2) → X) := ∏ i : Fin (n + 1), U (z i.castSucc, z i.succ)
  have hA : MeasurePreserving A (Measure.pi (fun _ : Fin (n + 2) ↦ μ))
      (Measure.pi (fun _ : M.ComponentVertices c ↦ μ)) := measurePreserving_piCongrLeft (fun _ ↦ μ) E
  have hAE (z : Fin (n + 2) → X) (i : Fin (n + 2)) : A z (E i) = z i :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  have hW : M.componentGramWeight c U ∘ A = G := by
    funext z
    rw [Function.comp_apply, M.componentGramWeight_string U hfirst hlast hpath]
    change (∏ i : Fin (n + 1), U (A z (E i.castSucc), A z (E i.succ))) = _
    simp only [hAE, G]
  let F (z : M.ComponentVertices c → X) := (z (E 0), z (E (Fin.last (n + 1))))
  have hF : Measurable F := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hMap := map_withDensity_comp_of_preserving hA (M.measurable_componentGramWeight c hU)
  rw [hW] at hMap
  change (((Measure.pi (fun _ : M.ComponentVertices c ↦ μ)).withDensity (M.componentGramWeight c U)).map F) = _
  rw [← hMap, Measure.map_map hF A.measurable]
  have hFE : F ∘ A = fun z : Fin (n + 2) → X ↦ (z 0, z (Fin.last (n + 1))) := by
    funext z
    simp only [Function.comp_apply, F, hAE]
  rw [hFE]
  exact map_gramStringWeight_endpoints μ U hU n

set_option maxHeartbeats 1500000 in
/-- The total mass of the physical ring component is the diagonal
kernel-power integral at its actual length. -/
theorem componentGramWeight_ring_mass (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) {root : ι} {n : ℕ}
    (hpath : M.orbit (n + 1) root = some root)
    (hmin : ∀ d, 0 < d → M.orbit d root = some root → n + 1 ≤ d) :
    (by
      classical
      let c := M.componentOf root
      exact ((Measure.pi fun _ : M.ComponentVertices c ↦ μ).withDensity (M.componentGramWeight c U)) Set.univ) =
      ∫⁻ x, kernelPower μ U n (x, x) ∂μ := by
  classical
  let c := M.componentOf root
  let E := (M.ringComponentEquiv (Nat.zero_lt_succ _) hpath hmin).trans (M.rootComponentVerticesEquiv root)
  let A := MeasurableEquiv.piCongrLeft (fun _ : M.ComponentVertices c ↦ X) E
  have hA : MeasurePreserving A (Measure.pi (fun _ : Fin (n + 1) ↦ μ))
      (Measure.pi (fun _ : M.ComponentVertices c ↦ μ)) := measurePreserving_piCongrLeft (fun _ ↦ μ) E
  have hAE (z : Fin (n + 1) → X) (i : Fin (n + 1)) : A z (E i) = z i :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  have hW (z : Fin (n + 1) → X) :
      M.componentGramWeight c U (A z) = gramRingWeight U n z := by
    rw [M.componentGramWeight_ring U hpath hmin]
    apply congrArg (gramRingWeight U n)
    exact funext fun i ↦ hAE z i
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← hA.lintegral_comp (M.measurable_componentGramWeight c hU)]
  simp_rw [hW]
  exact lintegral_gramRingWeight_flat_eq_kernelPower μ U hU n

end
end BoseEinstein.MarkedSegment.PartialMatching

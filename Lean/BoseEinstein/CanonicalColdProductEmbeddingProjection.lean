import BoseEinstein.CanonicalColdGramProductFubini

/-! # Finite-product projections with the exact omitted masses -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1400000 in
/-- The projection of a finite product measure onto an ordered
subcollection retains all chosen coordinate measures and multiplies
by the masses of the omitted coordinates. -/
theorem map_pi_along_embedding {ι J X : Type*} [Fintype ι] [Fintype J] [MeasurableSpace X]
    (f : J ↪ ι) (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map (fun x : ι → X ↦ fun j ↦ x (f j)) =
      (by classical exact ∏ i : {i : ι // i ∉ Set.range f}, μ i.val univ) •
        Measure.pi (fun j : J ↦ μ (f j)) := by
  classical
  let K := {i : ι // i ∉ Set.range f}
  let e₀ : J ≃ Set.range f := Equiv.ofInjective f f.injective
  let E : J ⊕ K ≃ ι := (e₀.sumCongr (Equiv.refl K)).trans (Equiv.Set.sumCompl (Set.range f))
  let C := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) E
  let S := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K ↦ X)
  let ν := Measure.pi (fun j : J ↦ μ (f j))
  let η := Measure.pi (fun i : K ↦ μ i.val)
  let A (x : ι → X) (j : J) := x (f j)
  have hC := measurePreserving_piCongrLeft μ E
  have hE₁ (j : J) : E (.inl j) = f j := rfl
  have hE₂ (i : K) : E (.inr i) = i.val := rfl
  have hS : MeasurePreserving S (Measure.pi (fun i : J ⊕ K ↦ μ (E i))) (ν.prod η) := by
    exact measurePreserving_sumPiEquivProdPi (fun i : J ⊕ K ↦ μ (E i))
  have hP : MeasurePreserving (S ∘ C.symm) (Measure.pi μ) (ν.prod η) := hS.comp (hC.symm C)
  have hA : A = Prod.fst ∘ (S ∘ C.symm) := by
    funext x j
    change x (f j) = C.symm x (.inl j)
    rw [← hE₁]
    exact (Equiv.piCongrLeft_symm_apply _ _ _ _).symm
  change (Measure.pi μ).map A = _
  rw [hA, ← Measure.map_map measurable_fst hP.measurable, hP.map_eq, Measure.map_fst_prod]
  congr 1
  exact Measure.pi_univ _

end
end BoseEinstein.MarkedSegment

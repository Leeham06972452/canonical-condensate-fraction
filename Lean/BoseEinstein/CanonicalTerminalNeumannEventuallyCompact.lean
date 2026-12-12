import BoseEinstein.CanonicalTerminalNeumannCompactness

/-! # Eventual physical bulk caps supply a compact set of local Gibbs states -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
open private finite_cutNeumannCell finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

/-- The thermodynamic hypotheses need hold only eventually. The canonical
sharp-cut states then eventually lie in a compact set of symmetric normal
expectations on the original local Cartesian Fock space. -/
theorem eventually_mem_compact_canonicalCartesianCutExpectation_of_bulkCaps
    {α : Type*} {ι : Filter α} (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (hSub : ∀ a, localHalfOpenCube o l ⊆ localHalfOpenCube 0 (b a).side.val)
    {J : (a : α) → Finset (Fin (b a).particles) → Type*}
    (B : ∀ a S, HilbertBasis (J a S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b a) S (localHalfOpenCube o l))))
    (hZ : ∀ᶠ a in ι, 0 < interactionPartitionFunction (b a) (v a) (T a))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ᶠ a in ι, (b a).density ≤ R)
    (hBulk : ∀ᶠ a in ι, (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C) :
    ∃ K : Set (LocalExpectation (CartesianCutFock (localHalfOpenCube o l))), IsCompact K ∧
      K ⊆ (↑(cartesianSymmetricNormalExpectations (localHalfOpenCube o l)) : Set _) ∧
      ∀ᶠ a in ι, canonicalCartesianCutExpectation (b a)
        (measurableSet_localHalfOpenCube o l) (hSub a) (B a) (v a) (T a) ∈ K := by
  let limitDomain := {a : α | 0 < interactionPartitionFunction (b a) (v a) (T a) ∧
    (b a).density ≤ R ∧ (2 * canonicalFreeEnergy (b a) (v a) (T a) -
      canonicalFreeEnergy (b a) (v a) (doubleTemperature (T a))) / (b a).volume ≤ C}
  let f (a : limitDomain) := canonicalCartesianCutExpectation (b a.val)
    (measurableSet_localHalfOpenCube o l) (hSub a.val) (B a.val) (v a.val) (T a.val)
  have hCompact : IsCompact (closure (range f)) :=
    isCompact_closure_range_canonicalCartesianCutExpectation_of_bulkCaps o hl
      (b ∘ Subtype.val) (v ∘ Subtype.val) (T ∘ Subtype.val) (fun a ↦ hSub a.val)
      (fun a ↦ B a.val) (fun a ↦ a.property.1) hC (fun a ↦ a.property.2.1) (fun a ↦ a.property.2.2)
  refine ⟨closure (range f), hCompact, ?_, ?_⟩
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨a, rfl⟩
    exact canonicalCartesianCutExpectation_mem_symmetricNormal (b a.val) (measurableSet_localHalfOpenCube o l)
      (hSub a.val) (fun S ↦ physicalCutNeumannBasis (b a.val) S o hl) (B a.val) (v a.val) (T a.val) a.property.1
  · filter_upwards [hZ, hDensity, hBulk] with a haZ haD haB
    exact subset_closure (mem_range_self (f := f) (⟨a, haZ, haD, haB⟩ : limitDomain))

end
end BoseEinstein

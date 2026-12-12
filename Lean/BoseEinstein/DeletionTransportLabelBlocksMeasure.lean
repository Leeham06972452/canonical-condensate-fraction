import BoseEinstein.DeletionTransportLabelBlocks
import BoseEinstein.DeletionTransportSeparatedGibbs

/-!
# Product coordinates for the deletion-transport label partition
-/

namespace BoseEinstein

open MeasureTheory

variable {A : Type*} [DecidableEq A]

/-- Regroup the positions indexed by the selected union into the two
exclusive blocks and the individual common-label blocks. -/
def deletionLabelBlockCoordinates (S₁ S₂ : Finset A) (X : Type*) [MeasurableSpace X] :
    (↥(S₁ ∪ S₂) → X) ≃ᵐ ((b : DeletionLabelBlock S₁ S₂) → DeletionBlockLabels S₁ S₂ b → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ b, DeletionBlockLabels S₁ S₂ b ↦ X)
    (deletionLabelBlockEquiv S₁ S₂).symm).trans
    (MeasurableEquiv.piCurry (fun b (_ : DeletionBlockLabels S₁ S₂ b) ↦ X))

@[simp] theorem deletionLabelBlockCoordinates_apply (S₁ S₂ : Finset A) {X : Type*}
    [MeasurableSpace X] (u : ↥(S₁ ∪ S₂) → X) (b : DeletionLabelBlock S₁ S₂)
    (a : DeletionBlockLabels S₁ S₂ b) :
    deletionLabelBlockCoordinates S₁ S₂ X u b a = u (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩) := by
  simp only [deletionLabelBlockCoordinates, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCurry, Sigma.curry, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]

/-- Grouping by the selected-support partition preserves the product
reference measure for arbitrary sigma-finite one-label reference laws. -/
theorem measurePreserving_deletionLabelBlockCoordinates (S₁ S₂ : Finset A) {X : Type*}
    [MeasurableSpace X] (μ : ↥(S₁ ∪ S₂) → Measure X) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (deletionLabelBlockCoordinates S₁ S₂ X) (Measure.pi μ)
      (Measure.pi (fun b ↦ Measure.pi (fun a ↦ μ (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)))) := by
  let e := deletionLabelBlockEquiv S₁ S₂
  let curry := MeasurableEquiv.piCurry (fun b (_ : DeletionBlockLabels S₁ S₂ b) ↦ X)
  have hCurry : MeasurePreserving curry.symm
      (Measure.pi (fun b ↦ Measure.pi (fun a ↦ μ (e ⟨b, a⟩))))
      (Measure.pi (fun a ↦ μ (e a))) :=
    measurePreserving_deletionBlockFlatten (fun a ↦ μ (e a))
  have h : MeasurePreserving (deletionLabelBlockCoordinates S₁ S₂ X).symm
      (Measure.pi (fun b ↦ Measure.pi (fun a ↦ μ (e ⟨b, a⟩)))) (Measure.pi μ) :=
    (measurePreserving_piCongrLeft μ e).comp hCurry
  exact h.symm

/-- The retained edges in the original selected union reindex to the
internal edges of the separated Gibbs graph. -/
theorem deletionLabelEdges_filter_retained (S₁ S₂ : Finset A)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) :
    deletionLabelEdges S₁ S₂ (E.filter (fun e ↦ ¬ DeletionDiscardedPair S₁ S₂ e.1 e.2)) =
      deletionSeparatedEdges (deletionLabelEdges S₁ S₂ E) := by
  classical
  ext e
  simp only [deletionSeparatedEdges, mem_deletionLabelEdges, Finset.mem_filter,
    deletionDiscardedPair_iff_block_ne, not_not]

/-- The Gibbs weight on the enlarged graph in block coordinates is the
weight on the selected union after discarding those two kinds of edges. -/
theorem deletionSeparatedGibbsWeight_labelBlockCoordinates (S₁ S₂ : Finset A)
    {X : Type*} [MeasurableSpace X] (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂)))
    (f : ↥(S₁ ∪ S₂) → X → ℝ) (H : X → X → ℝ) (u : ↥(S₁ ∪ S₂) → X) :
    deletionSeparatedGibbsWeight (deletionLabelEdges S₁ S₂ E)
      (fun b a ↦ f (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)) H
      (deletionLabelBlockCoordinates S₁ S₂ X u) =
      (∏ a, f a (u a)) * ∏ e ∈ E.filter (fun e ↦ ¬ DeletionDiscardedPair S₁ S₂ e.1 e.2),
        H (u e.1) (u e.2) := by
  simp only [deletionSeparatedGibbsWeight, deletionLabelBlockCoordinates_apply]
  congr 1
  · exact (deletionLabelBlockEquiv S₁ S₂).prod_comp (fun a ↦ f a (u a))
  · rw [← deletionLabelEdges_filter_retained, deletionLabelEdges, Finset.prod_map]
    refine Finset.prod_congr rfl (fun p _ ↦ ?_)
    let e := deletionLabelBlockEquiv S₁ S₂
    change H (u (e (e.symm p.1))) (u (e (e.symm p.2))) = H (u p.1) (u p.2)
    simp only [Equiv.apply_symm_apply]

end BoseEinstein

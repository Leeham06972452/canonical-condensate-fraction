import BoseEinstein.DeletionTransportGibbsSectionLoss

/-! # Whole-block sections in label coordinates -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {J X : Type*} {V : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (V j)] [MeasurableSpace X]

/-- The position labels belonging to one of the selected blocks. -/
def deletionPositionsInBlocks (S : Finset J) : Finset (Σ j, V j) :=
  Finset.univ.filter fun a ↦ a.1 ∈ S

@[simp] theorem mem_deletionPositionsInBlocks (S : Finset J) (a : Σ j, V j) :
    a ∈ deletionPositionsInBlocks S ↔ a.1 ∈ S := by
  simp [deletionPositionsInBlocks]

private def deletionBlockSectionEquiv (S : Finset J) :
    (Σ j : S, V j) ≃ ↥(deletionPositionsInBlocks (V := V) S) where
  toFun a := ⟨⟨a.1,a.2⟩, (mem_deletionPositionsInBlocks S _).2 a.1.property⟩
  invFun a := ⟨⟨a.1.1, (mem_deletionPositionsInBlocks S _).1 a.2⟩, a.1.2⟩
  left_inv := by rintro ⟨⟨j, hj⟩, x⟩; rfl
  right_inv := by rintro ⟨⟨j, x⟩, hj⟩; rfl

private def deletionBlockSectionFlatten (S : Finset J) :
    ((j : S) → V j → X) ≃ᵐ (↥(deletionPositionsInBlocks (V := V) S) → X) :=
  (MeasurableEquiv.piCurry (fun (j : S) (_ : V j) ↦ X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ↥(deletionPositionsInBlocks (V := V) S) ↦ X)
      (deletionBlockSectionEquiv S))

private theorem measurePreserving_deletionBlockSectionFlatten (μ : Measure X) [SigmaFinite μ] (S : Finset J) :
    MeasurePreserving (deletionBlockSectionFlatten (X := X) (V := V) S)
      (Measure.pi fun j : S ↦ Measure.pi fun _ : V j ↦ μ)
      (Measure.pi fun _ : ↥(deletionPositionsInBlocks (V := V) S) ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : ↥(deletionPositionsInBlocks (V := V) S) ↦ μ)
    (deletionBlockSectionEquiv S)).comp
      (measurePreserving_deletionBlockFlatten (fun _ : Σ j : S, V j ↦ μ))

variable [DecidableEq (Σ j, V j)]

private theorem deletionSectionUpdate_flatten (S : Finset J)
    (u : (j : J) → V j → X) (v : (j : S) → V j → X) (a : Σ j, V j) :
    deletionSectionUpdate S u v a.1 a.2 =
      deletionSectionUpdate (deletionPositionsInBlocks S) (fun a : Σ j, V j ↦ u a.1 a.2)
        (deletionBlockSectionFlatten S v) a := by
  by_cases h : a.1 ∈ S
  · have h' := (mem_deletionPositionsInBlocks S a).2 h
    rw [show deletionSectionUpdate S u v a.1 = v ⟨a.1,h⟩ from
      deletionSectionUpdate_selected S u v ⟨a.1,h⟩]
    rw [show deletionSectionUpdate (deletionPositionsInBlocks S)
      (fun a : Σ j, V j ↦ u a.1 a.2) (deletionBlockSectionFlatten S v) a =
        deletionBlockSectionFlatten S v ⟨a,h'⟩ from
      deletionSectionUpdate_selected _ _ _ ⟨a,h'⟩]
    rfl
  · rw [deletionSectionUpdate_exterior S u v h,
      deletionSectionUpdate_exterior _ _ _ (fun ha ↦ h ((mem_deletionPositionsInBlocks S a).1 ha))]

/-- A conditional partition computed in block coordinates is the same
as the partition over the individual positions in the selected blocks. -/
theorem deletionGibbsSectionPartition_eq_position (μ : Measure X) [SigmaFinite μ]
    (S : Finset J) (u : (j : J) → V j → X) (T : Finset ((Σ j, V j) × (Σ j, V j)))
    (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ) :
    deletionSectionPartition (fun j ↦ Measure.pi (fun _ : V j ↦ μ)) S (deletionGibbsWeight T f H) u =
      deletionSectionPartition (fun _ : Σ j, V j ↦ μ) (deletionPositionsInBlocks S)
        (deletionPositionGibbsWeight T (fun a ↦ f a.1 a.2) H) (fun a ↦ u a.1 a.2) := by
  unfold deletionSectionPartition
  rw [← (measurePreserving_deletionBlockSectionFlatten μ S).integral_comp']
  apply integral_congr_ae
  filter_upwards with v
  rw [deletionGibbsWeight_eq_position]
  congr 1
  funext a
  exact deletionSectionUpdate_flatten S u v a

/-- The hard-constraint weight in a block section is integrable when the
individual weights of its varying positions are integrable. -/
theorem integrable_deletionGibbsSectionWeight (μ : Measure X) [IsFiniteMeasure μ]
    (S : Finset J) (u : (j : J) → V j → X) (T : Finset ((Σ j, V j) × (Σ j, V j)))
    (f : (j : J) → V j → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (hf : ∀ j ∈ S, ∀ a, Integrable (f j a) μ)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) :
    Integrable (fun v ↦ deletionGibbsWeight T f (fun x y ↦ if bad x y then 0 else 1)
        (deletionSectionUpdate S u v)) (Measure.pi fun j : S ↦ Measure.pi fun _ : V j ↦ μ) := by
  have hI := integrable_deletionPositionGibbsSectionWeight μ (deletionPositionsInBlocks S)
    (fun a ↦ u a.1 a.2) T (fun a ↦ f a.1 a.2) bad
    (fun a ha ↦ hf a.1 ((mem_deletionPositionsInBlocks S a).1 ha) a.2) hBad
  refine ((measurePreserving_deletionBlockSectionFlatten μ S).integrable_comp_of_integrable hI).congr ?_
  filter_upwards with v
  rw [Function.comp_apply, deletionGibbsWeight_eq_position]
  congr 1
  funext a
  exact (deletionSectionUpdate_flatten S u v a).symm

omit [DecidableEq J] [DecidableEq (Σ j, V j)] in
/-- The joint partition also agrees with the integral in position coordinates. -/
theorem integral_deletionGibbsWeight_eq_position (μ : Measure X) [SigmaFinite μ]
    (T : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ) :
    (∫ u, deletionGibbsWeight T f H u ∂Measure.pi (fun j ↦ Measure.pi (fun _ : V j ↦ μ))) =
      ∫ v, deletionPositionGibbsWeight T (fun a ↦ f a.1 a.2) H v ∂Measure.pi (fun _ : Σ j, V j ↦ μ) := by
  simp_rw [deletionGibbsWeight_eq_position]
  let e := (MeasurableEquiv.piCurry (fun (j : J) (_ : V j) ↦ X)).symm
  have h : MeasurePreserving e (Measure.pi fun j ↦ Measure.pi fun _ : V j ↦ μ)
      (Measure.pi fun _ : Σ j, V j ↦ μ) :=
    measurePreserving_deletionBlockFlatten (fun _ : Σ j, V j ↦ μ)
  exact h.integral_comp' (deletionPositionGibbsWeight T (fun a ↦ f a.1 a.2) H)

end
end BoseEinstein

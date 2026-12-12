import BoseEinstein.DeletionTransportSubsectionLikelihood
import BoseEinstein.DeletionTransportGibbsLabelGeometry
import BoseEinstein.DeletionTransportGibbsFlatSections

/-! # Section likelihoods in the exclusive and common route blocks -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {A B X : Type*} [DecidableEq A] [DecidableEq B] [MeasurableSpace X]

private def deletionSectionLabelEquiv (e : A ≃ B) {S : Finset A} {T : Finset B}
    (h : ∀ a, a ∈ S ↔ e a ∈ T) : S ≃ T where
  toFun a := ⟨e a, (h a).1 a.property⟩
  invFun b := ⟨e.symm b, (h (e.symm b)).2 (by simpa only [e.apply_symm_apply] using b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)

/-- Uniform product section integrals are invariant under reindexing labels,
provided the reindexing matches the two resampled sections. -/
theorem deletionSectionPartition_reindex (μ : Measure X) [SigmaFinite μ]
    (e : A ≃ B) (S : Finset A) (T : Finset B) (h : ∀ a, a ∈ S ↔ e a ∈ T)
    (F : (A → X) → ℝ) (u : B → X) :
    deletionSectionPartition (fun _ : A ↦ μ) S F (u ∘ e) =
      deletionSectionPartition (fun _ : B ↦ μ) T (fun v ↦ F (v ∘ e)) u := by
  let e' := deletionSectionLabelEquiv e h
  let φ := MeasurableEquiv.piCongrLeft (fun _ : T ↦ X) e'
  have hMap : MeasurePreserving φ (Measure.pi fun _ : S ↦ μ) (Measure.pi fun _ : T ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : T ↦ μ) e'
  unfold deletionSectionPartition
  rw [← hMap.integral_comp']
  apply integral_congr_ae
  filter_upwards with w
  congr 1
  funext a
  by_cases ha : a ∈ S
  · have hb := (h a).1 ha
    simp [deletionSectionUpdate, ha, hb, φ, e', MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, deletionSectionLabelEquiv]
  · have hb : e a ∉ T := fun h' ↦ ha ((h a).2 h')
    simp [deletionSectionUpdate, ha, hb]

private theorem deletionPositionsInBlocks_selected (S₁ S₂ : Finset A) (second : Bool)
    (a : Σ j, DeletionBlockLabels S₁ S₂ j) :
    a ∈ deletionPositionsInBlocks (deletionSelectedBlocks S₁ S₂ second) ↔
      deletionLabelBlockEquiv S₁ S₂ a ∈ deletionLabelsIn (S₁ ∪ S₂) (if second then S₂ else S₁) := by
  cases second
  · simp only [mem_deletionPositionsInBlocks, Bool.false_eq_true, ite_false, mem_deletionLabelsIn]
    rw [← deletionLabelBlockOf_mem_selectedBlocks_left, deletionLabelBlockOf_equiv_apply]
  · simp only [mem_deletionPositionsInBlocks, ite_true, mem_deletionLabelsIn]
    rw [← deletionLabelBlockOf_mem_selectedBlocks_right, deletionLabelBlockOf_equiv_apply]

/-- The retained position partition for either draw is its partition over the
exclusive and common blocks chosen by that draw. -/
theorem deletionSectionPartition_labelBlockCoordinates (μ : Measure X) [SigmaFinite μ]
    (S₁ S₂ : Finset A) (second : Bool)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) (f : ↥(S₁ ∪ S₂) → X → ℝ)
    (H : X → X → ℝ) (u : ↥(S₁ ∪ S₂) → X) :
    deletionSectionPartition (fun j ↦ Measure.pi (fun _ : DeletionBlockLabels S₁ S₂ j ↦ μ))
        (deletionSelectedBlocks S₁ S₂ second)
        (deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
          (fun b a ↦ f (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)) H)
        (deletionLabelBlockCoordinates S₁ S₂ X u) =
      deletionSectionPartition (fun _ : ↥(S₁ ∪ S₂) ↦ μ)
        (deletionLabelsIn (S₁ ∪ S₂) (if second then S₂ else S₁))
        (deletionPositionGibbsWeight E f H) u := by
  classical
  rw [deletionGibbsSectionPartition_eq_position]
  let e := deletionLabelBlockEquiv S₁ S₂
  have hCoord : (fun a : Σ j, DeletionBlockLabels S₁ S₂ j ↦
      deletionLabelBlockCoordinates S₁ S₂ X u a.1 a.2) = u ∘ e := by
    funext a
    exact deletionLabelBlockCoordinates_apply S₁ S₂ u a.1 a.2
  rw [hCoord, deletionSectionPartition_reindex μ e _ _ (deletionPositionsInBlocks_selected S₁ S₂ second)]
  congr 1
  funext v
  have hWeight :
      deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
        (fun b a ↦ f (e ⟨b, a⟩)) H (deletionLabelBlockCoordinates S₁ S₂ X v) =
      deletionPositionGibbsWeight E f H v :=
    deletionGibbsWeight_labelBlockCoordinates S₁ S₂ E f H v
  rw [← hWeight, deletionGibbsWeight_eq_position]
  congr 1
  funext a
  exact (deletionLabelBlockCoordinates_apply S₁ S₂ v a.1 a.2).symm

/-- The retained section likelihood reindexes to the whole-block likelihood
of the corresponding route. This equality also holds at zero partitions. -/
theorem deletionSectionLikelihood_labelBlockCoordinates (μ : Measure X) [SigmaFinite μ]
    (S₁ S₂ : Finset A) (second : Bool)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) (f g : ↥(S₁ ∪ S₂) → X → ℝ)
    (H : X → X → ℝ) (u : ↥(S₁ ∪ S₂) → X) :
    deletionSectionLikelihood (fun j ↦ Measure.pi (fun _ : DeletionBlockLabels S₁ S₂ j ↦ μ))
        (deletionSelectedBlocks S₁ S₂ second)
        (deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
          (fun b a ↦ f (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)) H)
        (deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
          (fun b a ↦ g (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)) H)
        (deletionLabelBlockCoordinates S₁ S₂ X u) =
      deletionSectionLikelihood (fun _ : ↥(S₁ ∪ S₂) ↦ μ)
        (deletionLabelsIn (S₁ ∪ S₂) (if second then S₂ else S₁))
        (deletionPositionGibbsWeight E f H) (deletionPositionGibbsWeight E g H) u := by
  simp only [deletionSectionLikelihood, deletionSectionPartition_labelBlockCoordinates,
    deletionGibbsWeight_labelBlockCoordinates, deletionPositionGibbsWeight]

end
end BoseEinstein

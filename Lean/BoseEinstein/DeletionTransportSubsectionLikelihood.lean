import BoseEinstein.DeletionTransportRetainedConditional
import BoseEinstein.DeletionTransportNormalizeExterior

/-! # Section likelihoods after fixing a larger exterior -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {I X : Type*} [DecidableEq I] [MeasurableSpace X]

/-- The labels of a section (S) viewed as labels of a larger retained set (U). -/
def deletionLabelsIn (U S : Finset I) : Finset U :=
  Finset.univ.filter fun i ↦ (i : I) ∈ S

@[simp] theorem mem_deletionLabelsIn (U S : Finset I) (i : U) :
    i ∈ deletionLabelsIn U S ↔ (i : I) ∈ S := by
  simp [deletionLabelsIn]

private def deletionLabelsInEquiv {U S : Finset I} (hSU : S ⊆ U) :
    S ≃ ↥(deletionLabelsIn U S) where
  toFun i := ⟨⟨i, hSU i.property⟩, (mem_deletionLabelsIn U S _).2 i.property⟩
  invFun i := ⟨i.val, (mem_deletionLabelsIn U S _).1 i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def deletionSubsectionCoordinates {U S : Finset I} (hSU : S ⊆ U) :
    (S → X) ≃ᵐ (↥(deletionLabelsIn U S) → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : ↥(deletionLabelsIn U S) ↦ X)
    (deletionLabelsInEquiv hSU)

private theorem deletionSectionUpdate_split (U S : Finset I) (hSU : S ⊆ U)
    (y : {i // i ∉ U} → X) (v : U → X) (w : S → X) :
    deletionSectionUpdate S ((splitConfinedGroups (fun _ ↦ X) U).symm (y, v)) w =
      (splitConfinedGroups (fun _ ↦ X) U).symm
        (y, deletionSectionUpdate (deletionLabelsIn U S) v (deletionSubsectionCoordinates hSU w)) := by
  have hIn (v' : U → X) (i : U) :
      (splitConfinedGroups (fun _ ↦ X) U).symm (y, v') i = v' i := by
    simp [splitConfinedGroups, MeasurableEquiv.prodComm, i.property]
  have hOut (v' : U → X) (i : {j // j ∉ U}) :
      (splitConfinedGroups (fun _ ↦ X) U).symm (y, v') i = y i := by
    simp [splitConfinedGroups, MeasurableEquiv.prodComm, i.property]
  funext i
  by_cases hU : i ∈ U
  · rw [hIn _ ⟨i, hU⟩]
    by_cases hS : i ∈ S
    · simp only [deletionSectionUpdate, hS, dite_true, mem_deletionLabelsIn]
      rfl
    · simp only [deletionSectionUpdate, hS, dite_false, mem_deletionLabelsIn]
      exact hIn v ⟨i, hU⟩
  · have hS : i ∉ S := fun hi ↦ hU (hSU hi)
    simp only [deletionSectionUpdate, hS, dite_false, hOut _ ⟨i, hU⟩]

/-- A section partition can be computed inside any retained set that contains
all labels of the section while holding its exterior fixed. -/
theorem deletionSectionPartition_split (μ : Measure X) [SigmaFinite μ]
    (U S : Finset I) (hSU : S ⊆ U) (F : (I → X) → ℝ)
    (y : {i // i ∉ U} → X) (v : U → X) :
    deletionSectionPartition (fun _ : I ↦ μ) S F
        ((splitConfinedGroups (fun _ ↦ X) U).symm (y, v)) =
      deletionSectionPartition (fun _ : U ↦ μ) (deletionLabelsIn U S)
        (fun w ↦ F ((splitConfinedGroups (fun _ ↦ X) U).symm (y, w))) v := by
  have hMap : MeasurePreserving (deletionSubsectionCoordinates (X := X) hSU)
      (Measure.pi fun _ : S ↦ μ) (Measure.pi fun _ : ↥(deletionLabelsIn U S) ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : ↥(deletionLabelsIn U S) ↦ μ)
      (deletionLabelsInEquiv hSU)
  unfold deletionSectionPartition
  rw [← hMap.integral_comp']
  apply integral_congr_ae
  filter_upwards with w
  rw [deletionSectionUpdate_split U S hSU y v w]

/-- The likelihood of a section update is invariant under fixing the exterior
of any larger retained label set. -/
theorem deletionSectionLikelihood_split (μ : Measure X) [SigmaFinite μ]
    (U S : Finset I) (hSU : S ⊆ U) (F G : (I → X) → ℝ)
    (y : {i // i ∉ U} → X) (v : U → X) :
    deletionSectionLikelihood (fun _ : I ↦ μ) S F G
        ((splitConfinedGroups (fun _ ↦ X) U).symm (y, v)) =
      deletionSectionLikelihood (fun _ : U ↦ μ) (deletionLabelsIn U S)
        (fun w ↦ F ((splitConfinedGroups (fun _ ↦ X) U).symm (y, w)))
        (fun w ↦ G ((splitConfinedGroups (fun _ ↦ X) U).symm (y, w))) v := by
  simp only [deletionSectionLikelihood, deletionSectionPartition_split μ U S hSU]

variable [Fintype I]

/-- After fixing the common exterior of two nested label sets, section
likelihoods use exactly the retained Gibbs weights with its exclusion masks. -/
theorem deletionSectionLikelihood_split_retained (μ : Measure X) [SigmaFinite μ]
    (U S : Finset I) (hSU : S ⊆ U) (bad : X → X → Prop) [DecidableRel bad]
    (f g : I → X → ℝ) (hOutside : ∀ i ∉ U, g i = f i)
    (y : {i // i ∉ U} → X) (v : U → X)
    (hSupport :
      deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
        f (fun x z ↦ if bad x z then 0 else 1)
        ((splitConfinedGroups (fun _ ↦ X) U).symm (y, v)) ≠ 0) :
    deletionSectionLikelihood (fun _ : I ↦ μ) S
        (deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
          f (fun x z ↦ if bad x z then 0 else 1))
        (deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
          g (fun x z ↦ if bad x z then 0 else 1))
        ((splitConfinedGroups (fun _ ↦ X) U).symm (y, v)) =
      deletionSectionLikelihood (fun _ : U ↦ μ) (deletionLabelsIn U S)
        (fun w ↦ deletionRetainedPositionWeight U bad f (y, w))
        (fun w ↦ deletionRetainedPositionWeight U bad g (y, w)) v := by
  have hExt :
      (fun i : {i // i ∉ U} ↦ g i) = (fun i : {i // i ∉ U} ↦ f i) :=
    funext fun i ↦ hOutside i i.property
  rw [deletionPositionGibbsWeight_split_retained] at hSupport
  have hScale := (mul_ne_zero_iff.mp hSupport).1
  simp only [deletionSectionLikelihood_split μ U S hSU,
    deletionPositionGibbsWeight_split_retained, hExt]
  exact deletionSectionLikelihood_const_mul _ _ _ _ hScale hScale v

end
end BoseEinstein

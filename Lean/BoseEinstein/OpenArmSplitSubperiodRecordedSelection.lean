import BoseEinstein.OpenArmSplitSubperiodCutoffSelectionRelink
import BoseEinstein.OpenArmCanonicalFreeAssignments

/-! # Normalizing the free assignments in a physical selection coefficient -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere CanonicalSubperiodPair

noncomputable section

private theorem selection_eq_of_relabel_fixed {J : Type*} (E : J ≃ J) (s : J → Bool)
    (h : ∀ j, s j = true → E j = j) : s ∘ E.symm = s := by
  funext k
  obtain ⟨j, rfl⟩ := E.surjective k
  simp only [Function.comp_apply, E.symm_apply_apply]
  by_cases hj : s j = true
  · rw [h j hj]
  · by_cases he : s (E j) = true
    · have heq : E j = j := E.injective (h (E j) he)
      exact False.elim (hj (heq ▸ he))
    · exact (Bool.eq_false_iff.mpr hj).trans (Bool.eq_false_iff.mpr he).symm

variable (b : Box) (root : Fin b.particles) (v : Interaction) {r : ℝ} (hr : 0 < r)
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "X" => Torus b.side
local notation "I" => SubperiodSplitEndpointIndex root F
local notation "geom" => subperiodSplitFreezeData b root 0 0 r radius regularity clearance anchorCap visitorCap
local notation "modelAt" => fun first second (z : Z) ↦
  subperiodSplitEndpointModel b root v hr first second Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill (cutoffEdges geom first second F (Prod.fst z)) z

include hRoot in
/-- The actual cutoff coefficient depends on the assignments only through
the recorded anchors on frozen and selected marks, and on the endpoint
vector only through the selected pin coordinates. -/
theorem subperiodSplitCutoffSelectionWeight_eq_of_recorded
    (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (D : Finset (Fin b.particles)) (hFD : F ⊆ D)
    (z : Z) (u u' : I → X) (q : ℝ) (s : RemainingArm F → Bool)
    (hRecorded : ∀ d i, i ∈ D →
      (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
    (hIn : ∀ j, s j = true → j.val.1 ∈ D)
    (hPin : ∀ j, s j = true → u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F j)) :
    ((modelAt τ' σ') z).selectionWeight q s u' = ((modelAt τ σ) z).selectionWeight q s u := by
  have hFrozen (d : Fin 2) (i : Fin b.particles) (hi : i ∈ F) := hRecorded d i (hFD hi)
  let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
  have hFixed (j : RemainingArm F) (hj : s j = true) : E j = j := by
    apply Subtype.ext
    apply Prod.ext
    · change subperiodCanonicalAssignment τ' σ' j.val.2 ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1) = j.val.1
      rw [hRecorded j.val.2 j.val.1 (hIn j hj), Equiv.apply_symm_apply]
    · rfl
  have hMatch (j : RemainingArm F) (hj : s j = true) :
      u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F (E j)) := by
    rw [hFixed j hj]
    exact hPin j hj
  have h := subperiodSplitCutoffSelectionWeight_relink b root v hr τ σ τ' σ' F hRoot hFrozen
    radius regularity clearance anchorCap visitorCap baseline fill z u u' q s hMatch
  have hSel : s ∘ E.symm = s := selection_eq_of_relabel_fixed E s hFixed
  change ((modelAt τ' σ') z).selectionWeight q (s ∘ E.symm) u' = _ at h
  rw [hSel] at h
  exact h

include hRoot in
/-- Under the actual canonical recorded/free equivalence the cut
coefficient can be evaluated at the recorded representative and with
arbitrary fillers at all unselected pins. -/
theorem subperiodSplitCutoffSelectionWeight_eq_recordedRepresentative
    (D : Finset (Fin b.particles)) (hFD : F ⊆ D)
    (k l : CanonicalRecordedAnchors D) (α β : Equiv.Perm {i : Fin b.particles // i ∉ D})
    (z : Z) (u u' : I → X) (q : ℝ) (s : RemainingArm F → Bool)
    (hIn : ∀ j, s j = true → j.val.1 ∈ D)
    (hPin : ∀ j, s j = true → u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F j)) :
    let first := canonicalAssignmentRecordedFreeEquiv D (k, α)
    let second := canonicalAssignmentRecordedFreeEquiv D (l, β)
    let first' := canonicalRecordedAnchorRepresentative D k
    let second' := canonicalRecordedAnchorRepresentative D l
    ((modelAt first second) z).selectionWeight q s u = ((modelAt first' second') z).selectionWeight q s u' := by
  intro first second first' second'
  have hRecorded (d : Fin 2) (i : Fin b.particles) (hi : i ∈ D) :
      (subperiodCanonicalAssignment first second d).symm i =
        (subperiodCanonicalAssignment first' second' d).symm i := by
    fin_cases d
    · exact (relinkCanonicalAssignment D first' α).property i hi
    · exact (relinkCanonicalAssignment D second' β).property i hi
  exact (subperiodSplitCutoffSelectionWeight_eq_of_recorded b root v hr F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill first second first' second' D hFD
    z u u' q s hRecorded hIn hPin).symm

end
end BoseEinstein

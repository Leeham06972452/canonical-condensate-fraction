import BoseEinstein.OpenArmCanonicalSubperiodPairDeficits

/-! # Relinking a subperiod slice preserves the interaction of its lifts -/

namespace BoseEinstein

open OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box}
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

/-- Follow the original anchor of an arm to its new assigned mark. The
physical half and original anchor remain associated with the same lift. -/
def subperiodRelinkArm : (Fin b.particles × Fin 2) ≃ (Fin b.particles × Fin 2) where
  toFun j := (subperiodCanonicalAssignment τ' σ' j.2 ((subperiodCanonicalAssignment τ σ j.2).symm j.1), j.2)
  invFun j := (subperiodCanonicalAssignment τ σ j.2 ((subperiodCanonicalAssignment τ' σ' j.2).symm j.1), j.2)
  left_inv j := by simp
  right_inv j := by simp

@[simp] theorem subperiodRelinkArm_assignment (i : Fin b.particles) (d : Fin 2) :
    subperiodRelinkArm τ σ τ' σ' (subperiodCanonicalAssignment τ σ d i, d) =
      (subperiodCanonicalAssignment τ' σ' d i, d) := by
  simp [subperiodRelinkArm]

@[simp] theorem subperiodCanonicalAnchorTag_relink (j : Fin b.particles × Fin 2) :
    subperiodCanonicalAnchorTag τ' σ' (subperiodRelinkArm τ σ τ' σ' j) =
      subperiodCanonicalAnchorTag τ σ j := by
  simp [subperiodCanonicalAnchorTag, subperiodRelinkArm]

variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

include hFrozen in
theorem subperiodRelinkArm_mem_frozen_iff (j : Fin b.particles × Fin 2) :
    (subperiodRelinkArm τ σ τ' σ' j).1 ∈ F ↔ j.1 ∈ F := by
  let A := subperiodCanonicalAssignment τ σ j.2
  let A' := subperiodCanonicalAssignment τ' σ' j.2
  change A' (A.symm j.1) ∈ F ↔ j.1 ∈ F
  constructor
  · intro h
    have he : A.symm (A' (A.symm j.1)) = A.symm j.1 := by
      exact (hFrozen j.2 _ h).trans (A'.symm_apply_apply _)
    rwa [A.symm.injective he] at h
  · intro h
    have he : A.symm j.1 = A'.symm j.1 := hFrozen j.2 j.1 h
    rwa [he, Equiv.apply_symm_apply]

/-- Relinking which fixes the recorded frozen anchors reindexes the
surviving arm space by the same physical half and original label. -/
def subperiodRelinkRemainingArm : RemainingArm F ≃ RemainingArm F :=
  (subperiodRelinkArm τ σ τ' σ').subtypeEquiv fun j ↦
    not_congr (subperiodRelinkArm_mem_frozen_iff τ σ τ' σ' F hFrozen j).symm

namespace CanonicalSubperiodPair

include hFrozen in
private theorem live_relink_iff (d : Fin 2) (e : Comparison (b := b)) :
    Live τ σ F d e ↔ Live τ' σ' F d e := by
  have hL := subperiodRelinkArm_mem_frozen_iff τ σ τ' σ' F hFrozen
    (subperiodCanonicalAssignment τ σ d e.1, d)
  have hR := subperiodRelinkArm_mem_frozen_iff τ σ τ' σ' F hFrozen
    (subperiodCanonicalAssignment τ σ d e.2.1.val, d)
  simp only [subperiodRelinkArm_assignment] at hL hR
  exact (not_congr hL.symm).and (not_congr hR.symm)

/-- The pair carries the same ordered original physical labels after
relinking of the unfrozen names. -/
def relinkEdge : Edge τ σ F ≃ Edge τ' σ' F :=
  Equiv.sigmaCongrRight fun d ↦ Equiv.subtypeEquivRight (live_relink_iff τ σ τ' σ' F hFrozen d)

theorem relinkEdge_left (e : Edge τ σ F) :
    left τ' σ' F (relinkEdge τ σ τ' σ' F hFrozen e) =
      subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen (left τ σ F e) := by
  apply Subtype.ext
  exact (subperiodRelinkArm_assignment τ σ τ' σ' e.2.val.1 e.1).symm

theorem relinkEdge_right (e : Edge τ σ F) :
    right τ' σ' F (relinkEdge τ σ τ' σ' F hFrozen e) =
      subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen (right τ σ F e) := by
  apply Subtype.ext
  exact (subperiodRelinkArm_assignment τ σ τ' σ' e.2.val.2.1.val e.1).symm

theorem deficit_relinkEdge (v : Interaction) (r : ℝ) (a : RemainingArm F → CanonicalSubperiodLift b)
    (e : Edge τ σ F) :
    let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    let e' := relinkEdge τ σ τ' σ' F hFrozen e
    deficit τ' σ' F v r e' (fun j ↦ a (E.symm j.val)) =
      deficit τ σ F v r e (fun j ↦ a j.val) := by
  intro E e'
  have hL : E.symm (left τ' σ' F e') = left τ σ F e := by
    rw [relinkEdge_left τ σ τ' σ' F hFrozen e, E.symm_apply_apply]
  have hR : E.symm (right τ' σ' F e') = right τ σ F e := by
    rw [relinkEdge_right τ σ τ' σ' F hFrozen e, E.symm_apply_apply]
  unfold deficit
  change openArmCanonicalPairDeficit _ _ _ _
    (openArmPinnedSamplePath b.side r (a (E.symm (left τ' σ' F e'))).2,
      openArmPinnedSamplePath b.side r (a (E.symm (right τ' σ' F e'))).2) = _
  rw [hL, hR]
  rfl

/-- The full product of mutual physical factors is invariant when the same
lift array is indexed by the relinked mark names. -/
theorem prod_complements_relink (v : Interaction) (r : ℝ) (a : RemainingArm F → CanonicalSubperiodLift b) :
    let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    (∏ e : Edge τ' σ' F, ENNReal.ofReal (1 - deficit τ' σ' F v r e (fun j ↦ a (E.symm j.val)))) =
      ∏ e : Edge τ σ F, ENNReal.ofReal (1 - deficit τ σ F v r e (fun j ↦ a j.val)) := by
  intro E
  rw [← (relinkEdge τ σ τ' σ' F hFrozen).prod_comp]
  exact Finset.prod_congr rfl (fun e _ ↦ by rw [deficit_relinkEdge τ σ τ' σ' F hFrozen v r a e])

end CanonicalSubperiodPair
end
end BoseEinstein

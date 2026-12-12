import BoseEinstein.OpenArmCanonicalSubperiodDeletionProjection

/-! # The actual tagged diagonal deletion measure -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private measurable_subperiodRemainder_mk measurable_subperiodRemainder_of_fibres
  lintegral_canonicalSubperiodRemainderReference from BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "leftFibre" t => CanonicalAssignmentFibre (SubperiodRemainderTag.recorded t)
  (SubperiodRemainderTag.leftAssignment t)
local notation "rightFibre" t => CanonicalAssignmentFibre (SubperiodRemainderTag.recorded t)
  (SubperiodRemainderTag.rightAssignment t)

/-- The projection of the actual physical selected summands on one tag.
The two full assignments are retained until after deletion of the root. -/
def canonicalSubperiodTaggedDeletionFibre (t : SubperiodRemainderTag b) (q : ℝ) (Q : Set Pos) :
    Measure (SubperiodRemainderFibre b t) :=
  let split := splitCanonicalSubperiodRootBath b t.1 t.frozen t.root_not_mem_frozen
  let event := {p : SubperiodFrozenMarkExterior b t.frozen × UnfrozenMarkPositions b t.frozen |
    p.2 ⟨t.1, t.root_not_mem_frozen⟩ ∈ Q}
  ∑ a : leftFibre t, ∑ c : rightFibre t,
    ((canonicalSubperiodClosedSelectionSummand b v l hr a.val c.val t.frozen
      radius regularity clearance anchorCap visitorCap baseline fill q t.selection).restrict event).map
      (Prod.fst ∘ split)

/-- The diagonal deletion measure on the exact common remainder tags. -/
def canonicalSubperiodTaggedDeletionMeasure (T : Temperature) (q : ℝ) (Q : Set Pos) :
    Measure (SubperiodRemainder b) :=
  ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) •
    ∑ t : SubperiodRemainderTag b, (canonicalSubperiodTaggedDeletionFibre b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t q Q).map (Sigma.mk t)

private theorem subperiodRemainderFibreReference_eq_assignments (hl : 0 < l) (t : SubperiodRemainderTag b)
    (a : leftFibre t) (c : rightFibre t) :
    (canonicalSubperiodFrozenMarkPrior b l hr a.val c.val t.frozen).prod
      (volume : Measure (UnfrozenBathPositions b t.1 t.frozen)) = subperiodRemainderFibreReference b l hr t := by
  let e := splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen
  have hA := measurePreserving_splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen
    a.val c.val 0 0 hl hr
  have hC := measurePreserving_splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen
    t.leftAssignment t.rightAssignment 0 0 hl hr
  have hν := subperiodSplitFrozenReference_eq_fibre b t.1 l hr t.leftAssignment t.rightAssignment t.frozen
    t.root_not_mem_frozen hl t.recorded (subset_subperiodSplitRecordedMarkSet b t.frozen t.selection) a c
  change subperiodSplitFrozenReference b t.1 l hr a.val c.val t.frozen 0 0 =
    subperiodSplitFrozenReference b t.1 l hr t.leftAssignment t.rightAssignment t.frozen 0 0 at hν
  have hMap : (subperiodSplitFrozenReference b t.1 l hr a.val c.val t.frozen 0 0).map e = _ := hA.map_eq
  exact hMap.symm.trans ((congrArg (Measure.map e) hν).trans hC.map_eq)

local notation "grouped" => canonicalSubperiodGroupedDensity b l hr v radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1500000 in
private theorem measurable_subperiodTaggedDeletionBranch (t : SubperiodRemainderTag b)
    (a : leftFibre t) (c : rightFibre t) (q : ℝ) :
    Measurable (fun p : SubperiodRemainderFibre b t × Pos ↦
      subperiodSplitPositiveBranchWeight b t.1 v l hr a.val c.val t.frozen radius regularity clearance
        anchorCap visitorCap baseline fill t.root_not_mem_frozen q t.selection p.2 p.2
        ((splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen).symm p.1)) := by
  let D := SubperiodFrozenMarkExterior b t.frozen × UnfrozenMarkPositions b t.frozen
  let e := splitCanonicalSubperiodRootBath b t.1 t.frozen t.root_not_mem_frozen
  let f (p : D) :=
    canonicalSubperiodPhysicalEndpointBase b v l hr a.val c.val Finset.univ t.frozen radius
      regularity clearance anchorCap visitorCap baseline fill p *
      ENNReal.ofReal ((canonicalSubperiodCutoffEndpointModel b v hr a.val c.val t.frozen radius regularity
        clearance anchorCap visitorCap baseline fill p.1).selectionWeight q t.selection p.2)
  have hf : Measurable f := (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr a.val c.val
    Finset.univ t.frozen radius regularity clearance anchorCap visitorCap baseline fill).mul
    (measurable_canonicalSubperiodCutoffSelectionWeight b v hr a.val c.val t.frozen radius regularity
      clearance anchorCap visitorCap baseline fill q t.selection).ennreal_ofReal
  convert hf.comp e.symm.measurable using 1
  funext p
  let z := (splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen).symm p.1
  let d := splitCanonicalSubperiodFrozenMarks b t.frozen (subperiodDiagonalClosedRecord b t.1 p.2 z.1, z.2)
  have h := splitCanonicalSubperiodRootBath_diagonal b t.1 t.frozen t.root_not_mem_frozen p.2 z
  change e d = ((splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen) z, p.2) at h
  rw [MeasurableEquiv.apply_symm_apply] at h
  have hD : e.symm p = d := e.injective ((e.apply_symm_apply p).trans h.symm)
  change _ = f (e.symm p)
  rw [hD]
  exact subperiodSplitPositiveBranchWeight_diagonal_eq_closed b t.1 v l hr a.val c.val t.frozen
    t.root_not_mem_frozen radius regularity clearance anchorCap visitorCap baseline fill q t.selection p.2 z

private def taggedDiagonalBranch (t : SubperiodRemainderTag b) (q : ℝ) (a : leftFibre t) (c : rightFibre t)
    (p : SubperiodRemainderFibre b t × Pos) : ℝ≥0∞ :=
  subperiodSplitPositiveBranchWeight b t.1 v l hr a.val c.val t.frozen radius regularity clearance
    anchorCap visitorCap baseline fill t.root_not_mem_frozen q t.selection p.2 p.2
    ((splitSubperiodSplitFrozenMarks b t.1 t.frozen t.root_not_mem_frozen).symm p.1)

local notation "branch" => taggedDiagonalBranch b v l hr radius regularity clearance anchorCap visitorCap baseline fill

private theorem grouped_eq_sum_diagonalBranch (t : SubperiodRemainderTag b) (q : ℝ)
    (p : SubperiodRemainderFibre b t × Pos) :
    grouped q p.2 p.2 ⟨t, p.1⟩ = ∑ a : leftFibre t, ∑ c : rightFibre t, branch t q a c p := rfl

set_option maxHeartbeats 600000 in
private theorem canonicalSubperiodTaggedDeletionFibre_eq_withDensity
    (hl : 0 < l) (t : SubperiodRemainderTag b) (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) :
    canonicalSubperiodTaggedDeletionFibre b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill t q Q =
    (subperiodRemainderFibreReference b l hr t).withDensity
      (fun p ↦ ∫⁻ x in Q, grouped q x x ⟨t, p⟩) := by
  let κ := subperiodRemainderFibreReference b l hr t
  let w (a : leftFibre t) (c : rightFibre t) (p : SubperiodRemainderFibre b t) (x : Pos) :=
    branch t q a c (p, x)
  have hw (a : leftFibre t) (c : rightFibre t) :
      Measurable (branch t q a c) :=
    measurable_subperiodTaggedDeletionBranch b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill t a c q
  have hwS (a : leftFibre t) (c : rightFibre t) (p : SubperiodRemainderFibre b t) :
      Measurable (w a c p) := (hw a c).comp (measurable_prodMk_left (x := p))
  have hi (a : leftFibre t) (c : rightFibre t) :
      Measurable (fun p : SubperiodRemainderFibre b t ↦ ∫⁻ x in Q, w a c p x) :=
    (hw a c).lintegral_prod_right' (ν := (volume : Measure Pos).restrict Q)
  have hSum (p : SubperiodRemainderFibre b t) :
      (∫⁻ x in Q, grouped q x x ⟨t, p⟩) =
        ∑ a : leftFibre t, ∑ c : rightFibre t, ∫⁻ x in Q, w a c p x := by
    simp_rw [show ∀ x, grouped q x x ⟨t, p⟩ = ∑ a : leftFibre t, ∑ c : rightFibre t, w a c p x
      from fun x ↦ grouped_eq_sum_diagonalBranch b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill t q (p, x)]
    rw [lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ (fun c _ ↦ hwS a c p))]
    exact Finset.sum_congr rfl fun a _ ↦ lintegral_finsetSum _ (fun c _ ↦ hwS a c p)
  let e := splitCanonicalSubperiodRootBath b t.1 t.frozen t.root_not_mem_frozen
  let C := {p : SubperiodFrozenMarkExterior b t.frozen × UnfrozenMarkPositions b t.frozen |
    p.2 ⟨t.1, t.root_not_mem_frozen⟩ ∈ Q}
  let P (a : leftFibre t) (c : rightFibre t) :=
    ((canonicalSubperiodClosedSelectionSummand b v l hr a.val c.val t.frozen radius regularity clearance
      anchorCap visitorCap baseline fill q t.selection).restrict C).map (Prod.fst ∘ e)
  have hMap (a : leftFibre t) (c : rightFibre t) : P a c = κ.withDensity (fun p ↦ ∫⁻ x in Q, w a c p x) := by
    have h := map_canonicalSubperiodClosedSelectionSummand_deleteRoot b t.1 t.frozen t.root_not_mem_frozen v l hr
      a.val c.val radius regularity clearance anchorCap visitorCap baseline fill hl q t.selection Q hQ
    change P a c = ((canonicalSubperiodFrozenMarkPrior b l hr a.val c.val t.frozen).prod
      (volume : Measure (UnfrozenBathPositions b t.1 t.frozen))).withDensity (fun p ↦ ∫⁻ x in Q, w a c p x) at h
    rw [subperiodRemainderFibreReference_eq_assignments b l hr hl t a c] at h
    exact h
  ext A hA
  change (∑ a : leftFibre t, ∑ c : rightFibre t, P a c) A = (κ.withDensity
    (fun p ↦ ∫⁻ x in Q, grouped q x x ⟨t, p⟩)) A
  rw [withDensity_apply _ hA, show (fun p ↦ ∫⁻ x in Q, grouped q x x ⟨t, p⟩) = _ from funext hSum,
    lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ (fun c _ ↦ hi a c)), Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.finsetSum_apply, lintegral_finsetSum _ (fun c _ ↦ hi a c)]
  apply Finset.sum_congr rfl
  intro c _
  rw [hMap a c, withDensity_apply _ hA]

set_option maxHeartbeats 1500000 in
/-- The measure formed by physical root deletion and forgetting the
full assignments is the integrated diagonal density on the actual
tagged reference, with the original canonical normalization. -/
theorem canonicalSubperiodTaggedDeletionMeasure_eq_withDensity
    (hl : 0 < l) (T : Temperature) (q : ℝ) (Q : Set Pos) (hQ : MeasurableSet Q) :
    canonicalSubperiodTaggedDeletionMeasure b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T q Q =
    (canonicalSubperiodRemainderReference b l hr v T).withDensity (fun p ↦ ∫⁻ x in Q, grouped q x x p) := by
  let g (p : SubperiodRemainder b) := ∫⁻ x in Q, grouped q x x p
  have hg : Measurable g := by
    apply measurable_subperiodRemainder_of_fibres b
    intro t
    have hW : Measurable (fun y : SubperiodRemainderFibre b t × Pos ↦ grouped q y.2 y.2 ⟨t, y.1⟩) := by
      have h (a : leftFibre t) (c : rightFibre t) : Measurable (branch t q a c) :=
        measurable_subperiodTaggedDeletionBranch b v l hr radius regularity clearance anchorCap visitorCap
          baseline fill t a c q
      rw [show (fun y : SubperiodRemainderFibre b t × Pos ↦ grouped q y.2 y.2 ⟨t, y.1⟩) = _ from
        funext (grouped_eq_sum_diagonalBranch b v l hr radius regularity clearance anchorCap visitorCap baseline fill t q)]
      exact Finset.measurable_sum (Finset.univ : Finset (leftFibre t)) (fun a _ ↦
        Finset.measurable_sum (Finset.univ : Finset (rightFibre t)) (fun c _ ↦ h a c))
    exact hW.lintegral_prod_right'
  ext A hA
  rw [canonicalSubperiodTaggedDeletionMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_canonicalSubperiodRemainderReference b l hr v T _ (hg.indicator hA)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let e : SubperiodRemainderFibre b t → SubperiodRemainder b := Sigma.mk t
  have he := measurable_subperiodRemainder_mk b t
  rw [Measure.map_apply he hA, canonicalSubperiodTaggedDeletionFibre_eq_withDensity b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl t q Q hQ, withDensity_apply _ (he hA), ← lintegral_indicator (he hA)]
  apply lintegral_congr
  intro p
  change (e ⁻¹' A).indicator (g ∘ e) p = A.indicator g (e p)
  by_cases hp : e p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ e ⁻¹' A from hp)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ e ⁻¹' A from hp)]

end
end BoseEinstein

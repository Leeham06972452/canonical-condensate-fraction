import BoseEinstein.WarmTransportMovingGibbsProduct
import BoseEinstein.WarmTransportTaggedClosedLaw

/-! The common closed warm record in physical route order. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private deletionCompleteGibbsWeight_reindex from BoseEinstein.DeletionTransportOrderedRouteSection

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "B" => s.WarmTransportMovingExposed t G hRoot
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "S" => s.splitRootFreezeRecord F t.root

/-- The held record contains the unmoved exposed positions, the exterior
and frozen lifts, and the position of an auxiliary free mark off the route. -/
abbrev WarmTransportOrderedHeld :=
  (((s.WarmTransportFixedExposed t G hRoot → X) × s.ExteriorLiftArray) ×
    (FrozenArm F → s.FreezeArm)) × X

local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot

private def warmTransportOrderedIndex : Fin (m + 1) ≃ B :=
  (deletionOrderedRouteLabels mark).trans (s.warmTransportMovingExposedEquiv t G hRoot)

local notation "I" => s.warmTransportOrderedIndex t mark hRoot
local notation "order" => MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ X) (Equiv.symm I)

/-- Split the closed physical record into held data and positions of the
selected original marks in route order. -/
def warmTransportOrderedClosedRoute : C ≃ᵐ Held × (Fin (m + 1) → X) :=
  (S).trans (((M).prodCongr (MeasurableEquiv.refl X)).trans
    (moveIndependentMiddle.trans ((MeasurableEquiv.refl Held).prodCongr order)))

local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot

theorem splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm
    (a : Held) (u : Fin (m + 1) → X) :
    S ((E).symm (a, u)) = ((M).symm (a.1, u ∘ (I).symm), a.2) := by
  change S ((S).symm ((M).symm (a.1, (order).symm u), a.2)) = _
  rw [(S).apply_symm_apply]
  rfl

/-- Every ordered coordinate is the position of its original mark in
the closed physical record. -/
theorem warmTransportOrderedClosedRoute_position (p : C) (i : Fin (m + 1)) :
    (E p).2 i = p.1.1 (s.rootExposedVertex (mark i)) := by
  let z := E p
  have hp : (E).symm z = p := (E).symm_apply_apply p
  have h := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot z.1 z.2
  rw [hp] at h
  let j := deletionOrderedRouteLabels mark i
  let d := s.warmTransportMovingIndex t G hRoot j
  have hVertex : d.val = s.rootExposedVertex (mark i) := rfl
  have hPos := s.warmTransportSplitExposed_symm_moving t G hRoot z.1.1.1.1
    (z.2 ∘ (I).symm) (I i)
  have hRead : (S p).1.1.1 d = z.2 i := by
    rw [h, s.warmTransportSplitFreezeRecord_symm_apply]
    exact hPos.trans (congrArg z.2 ((I).symm_apply_apply i))
  have hOriginal : (S p).1.1.1 d = p.1.1 d.val := by
    rfl
  exact hRead.symm.trans (hOriginal.trans (congrArg p.1.1 hVertex))

variable [Fintype s.Exposed] [Fintype s.Exterior]

/-- The held law keeps all the original physical priors. -/
def warmTransportOrderedHeldMeasure : Measure Held :=
  (s.warmTransportFixedFreezeRecordMeasure t G hRoot).prod volume

instance : IsFiniteMeasure (s.warmTransportOrderedHeldMeasure t mark hRoot) := by
  unfold warmTransportOrderedHeldMeasure
  infer_instance

local notation "heldMeasure" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "closedPrior" => s.liftedExteriorMeasure ⊗ₘ
  openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel (Subtype.val j))

set_option maxHeartbeats 1000000 in
/-- The full prior has independent route positions after holding the
physical record fixed. -/
theorem measurePreserving_warmTransportOrderedClosedRoute (hFrozen : Disjoint G F) :
    MeasurePreserving E closedPrior ((heldMeasure).prod ρ) := by
  let νZ := s.rootRemovedFreezeRecordMeasure F t.root
  let νA := s.warmTransportFixedFreezeRecordMeasure t G hRoot
  let μB := Measure.pi (fun _ : B ↦ (volume : Measure X))
  let _ : IsFiniteMeasure νZ := by unfold νZ; infer_instance
  let _ : IsFiniteMeasure νA := by unfold νA; infer_instance
  let _ : IsFiniteMeasure μB := by unfold μB; infer_instance
  let _ : SigmaFinite νZ := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite νA := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite μB := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite (heldMeasure) := IsFiniteMeasure.toSigmaFinite _
  have hRootSplit : MeasurePreserving S closedPrior (νZ.prod volume) :=
    s.measurePreserving_splitRootFreezeRecord F t.root t.root_unfrozen
  have hMoving : MeasurePreserving M νZ (νA.prod μB) :=
    s.measurePreserving_warmTransportSplitFreezeRecord t G hRoot hFrozen
  have hSwap : MeasurePreserving moveIndependentMiddle ((νA.prod μB).prod (volume : Measure X))
      ((νA.prod volume).prod μB) := by
    have h₁ := measurePreserving_prodAssoc νA μB (volume : Measure X)
    have h₂ := (MeasurePreserving.id νA).prod
      (Measure.measurePreserving_swap (μ := μB) (ν := (volume : Measure X)))
    have h₃ := measurePreserving_prodAssoc νA (volume : Measure X) μB
    exact (h₃.symm MeasurableEquiv.prodAssoc).comp (h₂.comp h₁)
  have hOrder := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure X)) (I).symm
  exact ((MeasurePreserving.id heldMeasure).prod hOrder).comp
    (hSwap.comp ((hMoving.prod (MeasurePreserving.id (volume : Measure X))).comp hRootSplit))

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [DiscreteMeasurableSpace s.Arm]

/-- Positive selection density in the physical ordered coordinates. -/
def warmTransportOrderedClosedRouteWeight (q : ℝ) (p : Held × (Fin (m + 1) → X)) : ℝ :=
  s.warmTransportMovingBranchWeight t G hRoot v r reg clearance cap visitors fill p.1.2 q
    (p.1.1, p.2 ∘ (I).symm)

local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill

omit [Fintype s.Exposed] in
theorem measurable_warmTransportOrderedClosedRouteWeight (q : ℝ) : Measurable (w q) := by
  let g (z : Z × X) :=
    (s.openRootPositiveBranchWeight t v z.2 z.2 r reg clearance cap visitors fill q t.selection z.1).toReal
  have hg : Measurable g :=
    (s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q).ennreal_toReal
  have hw : w q = g ∘ (S) ∘ (E).symm := by
    funext p
    change g ((M).symm (p.1.1, p.2 ∘ (I).symm), p.1.2) = g (S ((E).symm p))
    rw [s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm]
  rw [hw]
  exact hg.comp ((S).measurable.comp (E).symm.measurable)

/-- The ordered unary uses the heat and tested-arm laws of that original
mark and its hard exclusions from all the held marks. -/
def warmTransportOrderedClosedRouteUnary (hFrozen : Disjoint G F)
    (a : Held) (i : Fin (m + 1)) (u : X) : ℝ :=
  s.warmTransportMovingGibbsUnary t G hFrozen v r reg clearance cap visitors fill hRoot a.2 a.1 (I i) u

local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance

set_option maxHeartbeats 1000000 in
omit [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportOrderedClosedRouteWeight_eq_gibbs
    (hFrozen : Disjoint G F)
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (q : ℝ) (a : Held) (u : Fin (m + 1) → X) :
    w q (a, u) =
      (s.warmTransportMovingFixedCoefficient t G v r reg clearance cap visitors fill a.2
        ((M).symm (a.1, fun _ ↦ 0)) q).toReal * deletionCompleteGibbsWeight bad
          (s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen a) u := by
  unfold warmTransportOrderedClosedRouteWeight
  rw [s.warmTransportMovingBranchWeight_eq_movingGibbsWeight t G hFrozen v r reg clearance cap visitors fill
    hRoot hSelected a.2 q a.1, deletionCompleteGibbsWeight_reindex (I)]
  have hu : (u ∘ (I).symm) ∘ I = u := funext fun i ↦ congrArg u ((I).symm_apply_apply i)
  rw [hu]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.WarmTransportHeldUnaryGeometry
import BoseEinstein.WarmTransportUnaryEnvelope

/-! A held moving label can be used as the free root of the same physical record. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private warm_openRootTestedArmKernel_diag from BoseEinstein.WarmTransportClosedSelection
open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2300000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "G" => deletionOrderedRouteSupport mark
local notation "F" => t.frozen
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "route" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "label" => deletionOrderedRouteLabels mark
local notation "base" => fun a : Held ↦ (s.warmTransportSplitFreezeRecord t G hRoot).symm (a.1, fun _ ↦ 0)
local notation "index" => warmTransportOrderedIndex s t mark hRoot

/-- Designate a retained unselected label as the free root without changing
the frozen set or which arms were selected. -/
abbrev warmTransportHeldFreeRoot (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (i : Fin (m + 1)) : s.FreeRootTag where
  frozen := F
  selection := t.selection
  root := mark i
  root_unfrozen := fun h ↦ Finset.disjoint_left.mp hFrozen (label i).property h
  root_unselected := fun _ ↦ Bool.eq_false_iff.mpr fun he ↦ hSelected _ he (label i).property

private theorem warmTransportHeldRouteEdit_apply (a : Held) (u : Pos) :
    (s.warmTransportSplitFreezeRecord t G hRoot).symm (a.1, u ∘ (index).symm) =
      s.warmTransportEditRemainder t G (u ∘ (label).symm) (base a) := by
  let e := s.warmTransportMovingExposedEquiv t G hRoot
  rw [s.warmTransportSplitFreezeRecord_symm_eq_edit]
  congr 1
  funext j
  change u ((label).symm (e.symm (e j))) = u ((label).symm j)
  rw [e.symm_apply_apply]

private theorem warmTransportHeldRouteEdit_attach (a : Held) (u : Pos) :
    (route).symm (a, u) = attachFreezeRecord s t.root a.2 F
      (s.warmTransportEditRemainder t G (u ∘ (label).symm) (base a)) := by
  let e := s.splitRootFreezeRecord F t.root
  have h := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  rw [warmTransportHeldRouteEdit_apply s t mark hRoot] at h
  change (route).symm (a, u) = e.symm (s.warmTransportEditRemainder t G (u ∘ (label).symm) (base a), a.2)
  apply e.injective
  rw [e.apply_symm_apply]
  exact h

private theorem warmTransportHeldCoordinateEdit_split (a : Held) (u : Pos) (i : Fin (m + 1)) (x : X) :
    (s.splitRootFreezeRecord F (mark i)) ((route).symm (a, Function.update u i x)) =
      (((s.splitRootFreezeRecord F (mark i)) ((route).symm (a, u))).1, x) := by
  let read (u : Pos) : G → X := u ∘ (label).symm
  let ins (u : Pos) := s.warmTransportEditRemainder t G (read u) (base a)
  have hAttach (u : Pos) : (route).symm (a, u) = attachFreezeRecord s t.root a.2 F (ins u) :=
    warmTransportHeldRouteEdit_attach s t mark hRoot a u
  have hP (u : Pos) : ((route).symm (a, u)).1.1 = s.warmSeamEditExposed G (read u)
      ((s.splitRootExposed t.root).symm (a.2, (base a).1.1)) := by
    rw [hAttach]
    change (s.splitRootExposed t.root).symm (a.2, (ins u).1.1) = _
    exact s.insertRootExposed_warmTransportEditRemainder t G (read u) hRoot a.2 (base a)
  have hAway (j : s.RootRemovedExposed (mark i)) :
      ((route).symm (a, Function.update u i x)).1.1 j.val = ((route).symm (a, u)).1.1 j.val := by
    rw [hP, hP]
    unfold warmSeamEditExposed
    split_ifs with h
    · have hne : (label).symm (Classical.choose h) ≠ i := by
        intro he
        have he' : (Classical.choose h : G) = label i := (Equiv.symm_apply_eq (label)).mp he
        have hVertex := Classical.choose_spec h
        rw [he'] at hVertex
        exact j.property hVertex.symm
      exact Function.update_of_ne hne _ _
    · rfl
  apply Prod.ext
  · rw [splitRootFreezeRecord_apply, splitRootFreezeRecord_apply]
    apply Prod.ext
    · apply Prod.ext
      · funext j
        exact hAway j
      · rw [hAttach, hAttach]
        rfl
    · rw [hAttach, hAttach]
      rfl
  · change ((route).symm (a, Function.update u i x)).1.1 (s.rootExposedVertex (mark i)) = x
    rw [← s.warmTransportOrderedClosedRoute_position t mark hRoot, (route).apply_symm_apply]
    exact Function.update_self i x u

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "raw" => s.warmTransportOrderedClosedRouteUnary t mark hRoot v r reg clearance cap visitors fill hFrozen

/-- Reopening a moving mark reads precisely the same ordinary held unary,
with only the marks outside the moving list used for its fixed clearance. -/
theorem warmTransportOrderedUnary_eq_rerooted_fixed
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (a : Held) (u : Pos) (i : Fin (m + 1)) :
    let t' := s.warmTransportHeldFreeRoot t mark hFrozen hSelected i
    let z' := (s.splitRootFreezeRecord F (mark i) ((route).symm (a, u))).1
    raw a i = s.warmRootFixedUnaryWeight t' v r reg clearance cap visitors fill (Finset.univ \ G) z' := by
  intro t' z'
  funext x
  let upd := Function.update u i x
  let p := (route).symm (a, upd)
  let read (u : Pos) : G → X := u ∘ (label).symm
  let zx := s.warmTransportEditRemainder t G (read upd) (base a)
  let c := s.warmTransportEditRemainder t G (fun _ ↦ x) (base a)
  let e' := s.splitRootFreezeRecord F (mark i)
  have hSplit : e' p = (z', x) := warmTransportHeldCoordinateEdit_split s t mark hRoot a u i x
  have hAttach : attachFreezeRecord s t.root a.2 F zx = p :=
    (warmTransportHeldRouteEdit_attach s t mark hRoot a upd).symm
  have hAttach' : attachFreezeRecord s t'.root x F z' = p := by
    change e'.symm (z', x) = p
    rw [← hSplit, e'.symm_apply_apply]
  let arm (d : Fin 2) : RemainingArm F := ⟨(mark i, d), t'.root_unfrozen⟩
  have hSame (d : Fin 2) : ∀ hj : (arm d).val.1 ∈ G, (fun _ : G ↦ x) ⟨(arm d).val.1, hj⟩ =
      read upd ⟨(arm d).val.1, hj⟩ := by
    intro hj
    change x = upd ((label).symm (label i))
    rw [(label).symm_apply_apply]
    exact (Function.update_self i x u).symm
  have hTest (d : Fin 2) : s.openRootTestedArmKernel t.root v a.2 a.2 r reg clearance cap visitors F fill
      (arm d) c univ = s.openRootTestedArmKernel t'.root v x x r reg clearance cap visitors F fill (arm d) z' univ := by
    have hKernel : s.openRootTestedArmKernel t.root v a.2 a.2 r reg clearance cap visitors F fill (arm d) c =
        s.openRootTestedArmKernel t.root v a.2 a.2 r reg clearance cap visitors F fill (arm d) zx :=
      s.openRootTestedArmKernel_warmTransportEditRemainder_congr t v r reg clearance cap visitors fill
        G hRoot hFrozen (fun _ ↦ x) (read upd) a.2 a.2 (base a) (arm d) (hSame d)
    rw [hKernel,
      warm_openRootTestedArmKernel_diag s v r reg clearance cap visitors fill t a.2 zx (arm d), hAttach,
      warm_openRootTestedArmKernel_diag s v r reg clearance cap visitors fill t' x z' (arm d), hAttach']
  have hHeat (d : Fin 2) : s.openRootOneArmHeat t a.2 a.2 c (mark i, d) =
      s.openRootOneArmHeat t' x x z' (mark i, d) := by
    rw [s.openRootOneArmHeat_warmTransportEditRemainder_congr t G hRoot _ _ a.2 a.2 (base a) (mark i, d)
      (hSame d)]
    unfold openRootOneArmHeat openRootArmPins
    simp only [ite_self]
    change bridgeEndpointKernel _ _ _ (s.armEndpoints (attachFreezeRecord s t.root a.2 F zx).1.1 _) =
      bridgeEndpointKernel _ _ _ (s.armEndpoints (attachFreezeRecord s t'.root x F z').1.1 _)
    rw [hAttach, hAttach']
  have hCenter (j : s.Active) (hj : j ∉ G) :
      s.warmTransportDiagonalPosition t a.2 (base a) j = s.openRootDeletionCenter t' z' j := by
    have hEdit := s.warmTransportDiagonalPosition_edit t G hRoot (read upd) a.2 (base a) j
    rw [dite_eq_right hj] at hEdit
    rw [← hEdit]
    have hj' : j ≠ t'.root := fun he ↦ hj (he ▸ (label i).property)
    change s.openRootPhysicalFreezeEnds t.root a.2 a.2 zx.1 j 0 = s.openRootPhysicalFreezeEnds t'.root 0 0 z'.1 j 0
    rw [s.openRootPhysicalFreezeEnds_congr_nonroot t' 0 0 x x z' j hj' 0,
      s.openRootPhysicalFreezeEnds_diag t a.2 zx.1, s.openRootPhysicalFreezeEnds_diag t' x z'.1]
    change s.physicalFreezeEnds (attachFreezeRecord s t.root a.2 F zx).1 j 0 =
      s.physicalFreezeEnds (attachFreezeRecord s t'.root x F z').1 j 0
    rw [hAttach, hAttach']
  have hMask : (∀ j ∉ G, clearance < torusDistance b.side x (s.warmTransportDiagonalPosition t a.2 (base a) j)) ↔
      x ∈ deletionRetainedFixedAllowed b.side (Finset.univ \ G) (s.openRootDeletionCenter t' z') clearance := by
    simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_exists, deletionTorusExclusionBall, mem_ofPred_eq, not_le]
    exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [hCenter j hj, torusDistance_comm b.side]
  unfold warmTransportOrderedClosedRouteUnary warmTransportMovingGibbsUnary
  rw [show (s.warmTransportMovingExposedEquiv t G hRoot).symm (index i) = label i from
    (s.warmTransportMovingExposedEquiv t G hRoot).symm_apply_apply (label i)]
  unfold warmTransportMovingUnary warmRootFixedUnaryWeight
  change (if _ then (∏ d : Fin 2, s.openRootOneArmHeat t a.2 a.2 c (mark i, d)) *
    (∏ d : Fin 2, s.openRootTestedArmKernel t.root v a.2 a.2 r reg clearance cap visitors F fill (arm d) c univ)
    else 0).toReal = _
  split_ifs with hx
  · rw [indicator_of_mem (hMask.mp hx)]
    simp only [hHeat, hTest, Fin.prod_univ_two, warmTransportRootArmKernel]
    congr 1
    ac_rfl
  · rw [indicator_of_notMem (fun h ↦ hx (hMask.mpr h)), ENNReal.toReal_zero]

end
end BoseEinstein.OpenArmWholePeriodStitch

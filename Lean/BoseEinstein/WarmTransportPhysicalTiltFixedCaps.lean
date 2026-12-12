import BoseEinstein.WarmTransportPhysicalTiltTrimmedVolume
import BoseEinstein.WarmTransportHeldUnaryFittedReroot

/-! The fine held fixed-position count is bounded by the actual endpoint
exclusion count at the fitted physical source reroot. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportReroot_anchor_eq from BoseEinstein.WarmTransportHeldUnaryFittedReroot
open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
attribute [local irreducible] torusDistance

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)
  (hFrozen : Disjoint (deletionOrderedRouteSupport route) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport route
local notation "Held" => s.WarmTransportOrderedHeld t route hRoute
local notation "E" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "I" => {i : s.Active // i ∉ G}

theorem card_warmTransportHeldFixedCenters_le_of_fitted_positiveSource
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (a : Held) (u : Fin (m + 1) → X) (i : Fin (m + 1)) (q : ℝ)
    (hr : 0 < r) :
    let p := (E).symm (a, u)
    let t' := s.warmTransportHeldFreeRoot t route hFrozen hSelected i
    let z := s.splitRootFreezeRecord F (route i) p
    s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z.1 →
    (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection p).toReal ≠ 0 →
    let A := s.warmTransportOrderedIncomingAnchor t route hRoute hFrozen a i
    ((Finset.univ : Finset I).filter fun j ↦
      torusDistance b.side A (s.warmTransportHeldPosition t route hRoute a j.val) ≤ 7 * r).card ≤
      4 * visitors + cap := by
  intro p t' z hFit hClosed A
  have hPos : (s.openRootPositiveBranchWeight t' v z.2 z.2 r reg clearance cap visitors fill q t'.selection z.1).toReal ≠ 0 := by
    rw [s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t' p q]
    exact hClosed
  have hAnchor : s.rootRecordAnchor t' 0 z.1 = A :=
    (warmTransportReroot_anchor_eq s t route hFrozen hSelected p i 0).trans
      (s.warmTransportOrderedIncomingAnchor_eq_physical t route hRoute hFrozen a u i).symm
  have hRoot (j : I) : j.val ≠ t'.root := by
    intro h
    exact j.property (h.symm ▸ (deletionOrderedRouteLabels route i).property)
  have hCenter (j : I) : s.openRootDeletionCenter t' z.1 j.val =
      s.warmTransportHeldPosition t route hRoute a j.val := by
    unfold openRootDeletionCenter
    rw [s.openRootPhysicalFreezeEnds_congr_nonroot t' 0 0 z.2 z.2 z.1 j.val (hRoot j) 0]
    have h := congrArg (fun p ↦ p j.val 0) (s.openRootPhysicalFreezeEnds_diag t' z.2 z.1.1)
    change s.openRootPhysicalFreezeEnds t'.root z.2 z.2 z.1.1 j.val 0 =
      s.physicalFreezeEnds ((s.splitRootFreezeRecord F t'.root).symm z).1 j.val 0 at h
    have hp : (s.splitRootFreezeRecord F t'.root).symm z = p :=
      (s.splitRootFreezeRecord F (route i)).symm_apply_apply p
    rw [hp] at h
    refine h.trans ?_
    rw [s.warmTransportHeldPosition_eq t route hRoute a u j.val j.property]
    simp only [physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior, s.freezePins_eq_exposed]
    rfl
  have hCount := s.card_warmTerminalNearbyEndpointExclusions_le t' r reg clearance cap visitors fill v
    z.1 z.2 0 q hPos hFit hr (le_refl r)
  refine (Finset.card_le_card_of_injOn (fun j : I ↦ (Sum.inr j.val : s.PhysicalFreezeVertex ⊕ s.Active))
    (t := _) ?_ ?_).trans hCount
  · intro j hj
    obtain ⟨_, hjNear⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨hRoot j, Finset.mem_univ _⟩),
      by rw [hAnchor]; exact (congrArg (fun x ↦ torusDistance b.side A x ≤ 7 * r) (hCenter j)).mpr hjNear⟩
  · intro j _ j' _ h
    exact Subtype.ext (Sum.inr.inj h)

end
end BoseEinstein.OpenArmWholePeriodStitch

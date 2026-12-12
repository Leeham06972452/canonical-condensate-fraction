import BoseEinstein.WarmTransportPhysicalSubrouteFitted
import BoseEinstein.DeletionTransportRouteComparison

/-! A positive sampled subroute fibre witnesses all the original
retained coordinate supports under the same physical closed law. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t route hRoute
local notation "E" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "w" => s.warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill
local notation "c" => s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportOrderedClosedRouteWeight_eq_closedDensity (p : C) (q : ℝ) :
    w q (E p) = (c q t.selection p).toReal := by
  have h := s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t p q
  have hSplit := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t route hRoute (E p).1 (E p).2
  rw [(E).symm_apply_apply] at hSplit
  rw [hSplit] at h
  exact congrArg ENNReal.toReal h

variable {n : ℕ} (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)

local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen

omit [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportPhysicalSubroute_witnessSupportsOriginal
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ deletionOrderedRouteSupport all)
    (a : Held) (u : Fin (m + 1) → X) (q : ℝ) (hPos : w q (a, u) ≠ 0) :
    let p := (E).symm (a, u)
    let z := EA p
    ∀ i, raw z.1 i (z.2 i) ≠ 0 := by
  intro p z i
  have hClosed := s.warmTransportOrderedClosedRouteWeight_eq_closedDensity t route hRoute v r reg clearance
    cap visitors fill p q
  change w q ((E) ((E).symm (a, u))) = _ at hClosed
  rw [(E).apply_symm_apply] at hClosed
  have hAllClosed := s.warmTransportOrderedClosedRouteWeight_eq_closedDensity t all hAll v r reg clearance
    cap visitors fill p q
  rw [← hClosed] at hAllClosed
  change s.warmTransportOrderedClosedRouteWeight t all hAll v r reg clearance cap visitors fill q z = _ at hAllClosed
  rcases z with ⟨a', u'⟩
  rw [s.warmTransportOrderedClosedRouteWeight_eq_gibbs t all hAll v r reg clearance cap visitors fill
    hFrozen hSelected q a' u'] at hAllClosed
  have hGibbs := right_ne_zero_of_mul (hAllClosed ▸ hPos)
  exact nonzero_of_deletionCompleteGibbsWeight (fun x y ↦ torusDistance b.side x y ≤ clearance)
    (raw a') u' hGibbs i

end
end BoseEinstein.OpenArmWholePeriodStitch

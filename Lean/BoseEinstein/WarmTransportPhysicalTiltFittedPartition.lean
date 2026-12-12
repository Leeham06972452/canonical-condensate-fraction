import BoseEinstein.WarmTransportPhysicalTiltFixedCaps

/-! The common warm edge partition is positive on a fitted physical
subroute, under the single local clearance budget. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
attribute [local irreducible] torusDistance

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  (hFrozen : Disjoint (deletionOrderedRouteSupport (ordered.trans all)) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m ↪ Child N)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "R" => ordered.trans all
local notation "G" => deletionOrderedRouteSupport R
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "E" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "fine" => s.warmTransportHeldFixedAllowed t R hRoute clearance
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t R hRoute hFrozen
local notation "extra" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "g" => s.warmTransportPhysicalEdgeTarget t all hAll clearance
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))

/-- Original fixed and unselected retained positions use the actual
visitor/anchor exclusion budget, independent of selected path length. -/
theorem warmTransportPhysicalSurvivingPartition_pos_of_fitted
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (a : Held) (u : Fin (m + 1) → X) (q : ℝ) (hN : 0 < N)
    (hWidth : r = torusMeshWidth b.side N) (hs : 0 ≤ clearance)
    (hsClear : clearance < r / 4)
    (hSmall : ((4 * visitors + cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    (hHome : ∀ j, anchor a j.castSucc ∈ torusMeshCell b.side (site j))
    (hFit : ∀ j : Fin m,
      let t' := s.warmTransportHeldFreeRoot t R hFrozen hSelected j.castSucc
      let z := (s.splitRootFreezeRecord F (R j.castSucc) ((E).symm (a, u))).1
      s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z)
    (hClosed : (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection
      ((E).symm (a, u))).toReal ≠ 0) :
    0 < ∫ y, deletionCompleteGibbsWeight bad (fun i ↦ (extra a).indicator (g (site i) (outer a))) y ∂ν := by
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hsr : clearance ≤ r := by linarith only [hsClear, hr]
  refine s.warmTransportPhysicalSurvivingPartition_pos t all hAll ordered hRoute clearance site a hN ?_ ?_
  · rw [← hWidth]
    linarith only [hsClear]
  · intro j
    have hCount := s.card_warmTransportHeldFixedCenters_le_of_fitted_positiveSource t R hRoute hFrozen
      v r reg clearance cap visitors fill hSelected a u j.castSucc q hr (hFit j) hClosed
    refine s.warmTransportHeldAllowed_trimmedCell_pos t R hRoute clearance a hN (site j)
      (anchor a j.castSucc) hs hsr ?_ hCount (hWidth ▸ hSmall)
    intro x hx
    have hCell := torusTrimmedMeshCell_subset b.side hN (site j) (show 0 ≤ (1 / 4 : ℝ) by norm_num) hx
    have hNear := torusDistance_le_of_mem_torusMeshCell b.side hN (site j) (hHome j) hCell
    rw [← hWidth] at hNear
    linarith only [hNear, hr]

end
end BoseEinstein.OpenArmWholePeriodStitch

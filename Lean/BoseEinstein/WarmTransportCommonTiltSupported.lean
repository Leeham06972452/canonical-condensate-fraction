import BoseEinstein.WarmTransportCommonTiltComparison
import BoseEinstein.WarmTransportHeldUnaryGeometry

/-! The dominated common target and its resampling weights are
nonnegative, and its source points use the two original chord supports. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
attribute [local irreducible] torusDistance

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "target" => s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill

theorem warmTransportCommonEdgeTarget_nonneg (site : Child N) (i j : Fin (n + 1)) (low : ℝ) (a : AllHeld)
    (x : X) : 0 ≤ target site i j low a x := by
  unfold warmTransportCommonEdgeTarget deletionNormalizedDensity
  exact div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)

theorem warmTransportCommonEdgeTarget_support (site : Child N) (i j : Fin (n + 1)) {low : ℝ} (hLow : 0 < low)
    (a : AllHeld) (x : X) (hx : target site i j low a x ≠ 0) :
    torusDistance b.side (s.warmTransportOrderedIncomingAnchor t all hAll hFrozen a i) x ≤ 6 * r ∧
      torusDistance b.side (s.warmTransportOrderedIncomingAnchor t all hAll hFrozen a j) x ≤ 6 * r := by
  have h := s.mem_warmTransportCommonEdgeAllowed_of_target_ne_zero t all hAll hFrozen v r reg clearance cap visitors fill
    site i j low a x hx
  have hRaw (l : Fin (n + 1)) (hl : low ≤ f l (a, x)) : raw a l x ≠ 0 := by
    intro hz
    have hPos := hLow.trans_le hl
    unfold warmTransportOrderedNormalizedUnary deletionNormalizedDensity at hPos
    rw [hz, zero_div] at hPos
    exact (lt_irrefl _) hPos
  exact ⟨s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero t all hAll hFrozen v r reg clearance cap
    visitors fill a i x (hRaw i h.1.2), s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero
      t all hAll hFrozen v r reg clearance cap visitors fill a j x (hRaw j h.2)⟩

variable (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all)) (site : Fin m → Child N) (low : ℝ)

local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "tilt" =>
  s.warmTransportCommonTiltUnary t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "W" =>
  s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low

theorem warmTransportCommonTiltWeight_nonneg (second : Bool) (p : Held × (Fin (m + 1) → X)) :
    0 ≤ W second p := by
  have hu (i : Fin (m + 1)) (x : X) : 0 ≤ tilt second p.1 i x := by
    have hEdge (j : Fin m) := s.warmTransportCommonEdgeTarget_nonneg t all hAll hFrozen v r reg clearance cap visitors fill
      (site j) (ordered j.castSucc) (ordered j.succ) low (outer p.1) x
    have hUnary (i : Fin (m + 1)) := s.warmTransportOrderedNormalizedUnary_nonneg t all hAll hFrozen
      v r reg clearance cap visitors fill (ordered i) (outer p.1, x)
    cases second
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_zero] using hUnary 0
      · simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_succ] using hEdge j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_last] using hUnary (Fin.last m)
      · simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_castSucc] using hEdge j
  unfold warmTransportCommonTiltWeight
  rw [deletionCompleteGibbsWeight_eq_indicator]
  split
  · exact Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun x _ ↦ hu i x) (p.2 i)
  · exact le_rfl

end
end BoseEinstein.OpenArmWholePeriodStitch

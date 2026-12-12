import BoseEinstein.WarmTransportCommonEdgeVolume
import BoseEinstein.WarmTransportOrderedTerminalIntensity

/-! The two actual warm route tilts use one held record, one dominated edge
target per step, and the same mutual clearance interactions. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
attribute [local irreducible] torusDistance warmTransportHeldOfSubroute warmTransportCommonEdgeTarget
  warmTransportOrderedNormalizedUnary warmTransportHeldFixedAllowed

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "Route" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t Route hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll Route hRoute
local notation "mask" => s.warmTransportHeldFixedAllowed t Route hRoute clearance
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "g" => fun (j : Fin m) ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site j) (ordered j.castSucc) (ordered j.succ) low
local notation "bad" => fun u v ↦ torusDistance b.side u v ≤ clearance
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))

/-- At either endpoint its own unary is kept. Every other selected label
uses the common target on its intervening edge. -/
def warmTransportCommonTiltUnary (second : Bool) (a : Held) (i : Fin (m + 1)) : X → ℝ :=
  if second then
    Fin.lastCases (fun x ↦ f (ordered (Fin.last m)) (outer a, x)) (fun j ↦ g j (outer a)) i
  else
    Fin.cases (fun x ↦ f (ordered 0) (outer a, x)) (fun j ↦ g j (outer a)) i

local notation "tilt" =>
  s.warmTransportCommonTiltUnary t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low

/-- The conditional route weight also imposes the physical fine held mask
from the unselected retained marks and all originally fixed marks. -/
def warmTransportCommonTiltWeight (second : Bool) (p : Held × (Fin (m + 1) → X)) : ℝ :=
  deletionCompleteGibbsWeight bad (fun i ↦ (mask p.1).indicator (tilt second p.1 i)) p.2

variable [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]

theorem measurable_warmTransportCommonTiltUnary (second : Bool) (i : Fin (m + 1)) :
    Measurable (fun p : Held × X ↦ tilt second p.1 i p.2) := by
  have hOuter : Measurable (outer : Held → _) :=
    s.measurable_warmTransportHeldOfSubroute t all hAll Route hRoute
  have hEdge (j : Fin m) : Measurable (fun p : Held × X ↦ g j (outer p.1) p.2) :=
    (s.measurable_warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill (site j)
      (ordered j.castSucc) (ordered j.succ) low).comp
      ((hOuter.comp measurable_fst).prodMk measurable_snd)
  have hU (j : Fin (n + 1)) : Measurable (fun p : Held × X ↦ f j (outer p.1, p.2)) :=
    (s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen j).comp
      ((hOuter.comp measurable_fst).prodMk measurable_snd)
  cases second
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_zero] using hU (ordered 0)
    · simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_succ] using hEdge j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_last] using hU (ordered (Fin.last m))
    · simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_castSucc] using hEdge j

local notation "W" => s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low

theorem measurable_warmTransportCommonTiltWeight (second : Bool) : Measurable (W second) := by
  let P := Held × (Fin (m + 1) → X)
  let B := {p : P | ∀ i j : Fin (m + 1), i ≠ j → ¬ bad (p.2 i) (p.2 j)}
  have hB : MeasurableSet B := by
    change MeasurableSet {p : P | ∀ i j : Fin (m + 1), i ≠ j →
      ¬ torusDistance b.side (p.2 i) (p.2 j) ≤ clearance}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · have hPair : Measurable (fun p : P ↦ (p.2 i, p.2 j)) :=
        ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply j).comp measurable_snd)
      have hD : Measurable (fun p : P ↦ torusDistance b.side (p.2 i) (p.2 j)) :=
        (continuous_torusDistance b.side).measurable.comp hPair
      simpa [hij] using (measurableSet_lt (measurable_const (a := clearance)) hD)
  have hTilt (i : Fin (m + 1)) :
      Measurable (fun p : Held × X ↦ (mask p.1).indicator (tilt second p.1 i) p.2) := by
    let A := {p : Held × X | p.2 ∈ mask p.1}
    have hA := s.measurableSet_warmTransportHeldFixedAllowed_joint t Route hRoute clearance
    have hT := s.measurable_warmTransportCommonTiltUnary t all hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill site low second i
    have hEq (p : Held × X) : (mask p.1).indicator (tilt second p.1 i) p.2 =
        A.indicator (fun q : Held × X ↦ tilt second q.1 i q.2) p := by
      by_cases h : p ∈ A
      · rw [indicator_of_mem h, indicator_of_mem (show p.2 ∈ mask p.1 from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show p.2 ∉ mask p.1 from h)]
    simpa only [funext hEq] using hT.indicator hA
  have hProd : Measurable (fun p : P ↦ ∏ i, (mask p.1).indicator (tilt second p.1 i) (p.2 i)) :=
    Finset.measurable_prod _ fun i _ ↦ (hTilt i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  unfold warmTransportCommonTiltWeight
  simp_rw [deletionCompleteGibbsWeight_eq_indicator]
  exact hProd.ite hB measurable_const

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.WarmTransportCommonTiltedRoute

/-! The dominated physical common edge already obeys original fixed
clearance, so the tilted conditional needs only the extra retained mask. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000

variable {b : Box} {k n N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "aa" => s.warmTransportHeldFixedAllowed t all hAll clearance
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "target" => s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill

theorem mem_warmTransportCommonEdgeAllowed_of_target_ne_zero
    (site : Child N) (i j : Fin (n + 1)) (low : ℝ) (a : AllHeld) (x : X)
    (hx : target site i j low a x ≠ 0) :
    x ∈ s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill site i j low a := by
  by_contra h
  exact hx (by simp only [warmTransportCommonEdgeTarget, deletionNormalizedDensity, indicator_of_notMem h, zero_div])

theorem warmTransportCommonEdgeTarget_mem_fixedAllowed
    (site : Child N) (i j : Fin (n + 1)) {low : ℝ} (hLow : 0 < low) (a : AllHeld) (x : X)
    (hx : target site i j low a x ≠ 0) : x ∈ aa a := by
  have h := s.mem_warmTransportCommonEdgeAllowed_of_target_ne_zero t all hAll hFrozen v r reg clearance cap visitors fill
    site i j low a x hx
  exact s.warmTransportOrderedNormalizedUnary_mem_fixedAllowed t all hAll clearance v r reg cap visitors fill
    hFrozen a i x (hLow.trans_le h.1.2).ne'

variable {m : ℕ} (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  (site : Fin m → Child N) {low : ℝ}

local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "fixed" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "tilt" =>
  s.warmTransportCommonTiltUnary t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "W" =>
  s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low

private theorem warmTransportCommonTiltUnary_fixedAllowed (hLow : 0 < low) (second : Bool) (a : Held)
    (i : Fin (m + 1)) (x : X) (hx : tilt second a i x ≠ 0) : x ∈ aa (outer a) := by
  have he (j : Fin m) (h : target (site j) (ordered j.castSucc) (ordered j.succ) low (outer a) x ≠ 0) :
      x ∈ aa (outer a) :=
    s.warmTransportCommonEdgeTarget_mem_fixedAllowed t all hAll hFrozen v r reg clearance cap visitors fill
      (site j) (ordered j.castSucc) (ordered j.succ) hLow (outer a) x h
  have hF (i : Fin (m + 1)) (h : f (ordered i) (outer a, x) ≠ 0) : x ∈ aa (outer a) :=
    s.warmTransportOrderedNormalizedUnary_mem_fixedAllowed t all hAll clearance
      v r reg cap visitors fill hFrozen (outer a) (ordered i) x h
  cases second
  · refine Fin.cases ?_ (fun j ↦ ?_) i hx
    · intro hx
      exact hF 0 (by simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_zero] using hx)
    · intro hx
      exact he j (by simpa only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_succ] using hx)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i hx
    · intro hx
      exact hF (Fin.last m) (by simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_last] using hx)
    · intro hx
      exact he j (by simpa only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_castSucc] using hx)

theorem warmTransportCommonTiltWeight_eq_extraMask (hLow : 0 < low) (second : Bool)
    (a : Held) (u : Fin (m + 1) → X) :
    W second (a, u) = deletionCompleteGibbsWeight (fun x y ↦ torusDistance b.side x y ≤ clearance)
      (fun i ↦ (fixed a).indicator (tilt second a i)) u := by
  have hSub : deletionOrderedRouteSupport R ⊆ deletionOrderedRouteSupport all := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  unfold warmTransportCommonTiltWeight
  rw [s.warmTransportHeldFixedAllowed_subroute_eq t all hAll R hRoute clearance hSub]
  congr 1
  funext i x
  by_cases hx : tilt second a i x = 0
  · simp [indicator_apply, hx]
  · have hFixed := warmTransportCommonTiltUnary_fixedAllowed s t all hAll hFrozen v r reg clearance cap visitors fill
      ordered hRoute site hLow second a i x hx
    simp only [indicator_apply, mem_inter_iff, hFixed, true_and]

end
end BoseEinstein.OpenArmWholePeriodStitch

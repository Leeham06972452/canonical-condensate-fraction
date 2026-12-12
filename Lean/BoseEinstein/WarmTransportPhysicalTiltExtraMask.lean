import BoseEinstein.WarmTransportPhysicalTiltedRoute
import BoseEinstein.WarmTransportSubrouteExtraMask

/-! The actual warm tilted route weights need additional clearance only
from the retained labels outside that route. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
attribute [local irreducible] torusDistance

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N)

local notation "X" => Torus b.side
local notation "G" => deletionOrderedRouteSupport all
local notation "Route" => ordered.trans all
local notation "H" => deletionOrderedRouteSupport Route
local notation "Held" => s.WarmTransportOrderedHeld t Route hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll Route hRoute
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "g" => s.warmTransportPhysicalEdgeTarget t all hAll clearance
local notation "tilt" =>
  s.warmTransportPhysicalTiltUnary t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site
local notation "W" =>
  s.warmTransportPhysicalTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site
local notation "bad" => fun u v ↦ torusDistance b.side u v ≤ clearance

private theorem warmTransportPhysicalTiltUnary_mem_fixedAllowed (second : Bool) (a : Held)
    (i : Fin (m + 1)) (x : X) (hx : tilt second a i x ≠ 0) :
    x ∈ s.warmTransportHeldFixedAllowed t all hAll clearance (outer a) := by
  cases second
  · refine Fin.cases ?_ (fun j ↦ ?_) i hx
    · intro hx
      exact s.warmTransportOrderedNormalizedUnary_mem_fixedAllowed t all hAll clearance v r reg cap visitors fill
        hFrozen (outer a) (ordered 0) x (by
          simpa only [warmTransportPhysicalTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_zero] using hx)
    · intro hx
      exact s.warmTransportPhysicalEdgeTarget_mem_fixedAllowed t all hAll clearance (site j) (outer a) x (by
        simpa only [warmTransportPhysicalTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_succ] using hx)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i hx
    · intro hx
      exact s.warmTransportOrderedNormalizedUnary_mem_fixedAllowed t all hAll clearance v r reg cap visitors fill
        hFrozen (outer a) (ordered (Fin.last m)) x (by
          simpa only [warmTransportPhysicalTiltUnary, ite_true, Fin.lastCases_last] using hx)
    · intro hx
      exact s.warmTransportPhysicalEdgeTarget_mem_fixedAllowed t all hAll clearance (site j) (outer a) x (by
        simpa only [warmTransportPhysicalTiltUnary, ite_true, Fin.lastCases_castSucc] using hx)

/-- The additional torus hard mask uses just the retained physical
positions kept fixed by the route resampling. -/
theorem warmTransportPhysicalTiltWeight_eq_extraMask (second : Bool)
    (a : Held) (u : Fin (m + 1) → X) :
    W second (a, u) = deletionCompleteGibbsWeight bad (fun i ↦
      (s.warmTransportSubrouteExtraAllowed t all Route hRoute clearance a).indicator (tilt second a i)) u := by
  have hSub : H ⊆ G := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  unfold warmTransportPhysicalTiltWeight
  rw [s.warmTransportHeldFixedAllowed_subroute_eq t all hAll Route hRoute clearance hSub]
  congr 1
  funext i x
  by_cases hx : tilt second a i x = 0
  · simp [indicator_apply, hx]
  · have hFixed := s.warmTransportPhysicalTiltUnary_mem_fixedAllowed t all hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill site second a i x hx
    simp only [indicator_apply, mem_inter_iff, hFixed, true_and]

end
end BoseEinstein.OpenArmWholePeriodStitch

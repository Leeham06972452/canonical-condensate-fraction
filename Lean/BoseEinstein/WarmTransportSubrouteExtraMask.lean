import BoseEinstein.WarmTransportPhysicalEdgeTarget
import BoseEinstein.WarmTransportOrderedTerminalIntensity

/-! The retained unary and edge target already exclude the original
fixed marks, leaving only additional retained coordinates in a subroute. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportOrderedIndex from BoseEinstein.WarmTransportOrderedClosedRoute

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local irreducible] torusDistance

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport all
local notation "H" => deletionOrderedRouteSupport route
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "RouteHeld" => s.WarmTransportOrderedHeld t route hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll route hRoute
local notation "M" => s.warmTransportSplitFreezeRecord t G hAll

variable (clearance : ℝ)

local notation "allMask" => s.warmTransportHeldFixedAllowed t all hAll clearance
local notation "routeMask" => s.warmTransportHeldFixedAllowed t route hRoute clearance

/-- The additional mask when conditioning on a selected subroute consists
of the originally retained labels outside the subroute. -/
def warmTransportSubrouteExtraAllowed (a : RouteHeld) : Set X :=
  {u | ∀ i ∈ G, i ∉ H →
    clearance < torusDistance b.side u (s.warmTransportHeldPosition t route hRoute a i)}

theorem warmTransportHeldFixedAllowed_subroute_eq
    (hSubset : H ⊆ G) (a : RouteHeld) :
    routeMask a = allMask (outer a) ∩ s.warmTransportSubrouteExtraAllowed t all route hRoute clearance a := by
  let p := (ER).symm (a, fun _ ↦ 0)
  have hPos (i : s.Active) (hi : i ∉ G) :
      s.warmTransportHeldPosition t all hAll (outer a) i =
        s.warmTransportHeldPosition t route hRoute a i := by
    have h := s.warmTransportHeldPosition_eq t all hAll (EA p).1 (EA p).2 i hi
    rw [(EA).symm_apply_apply] at h
    exact h
  ext u
  constructor
  · intro hu
    refine ⟨?_, fun i _ hi ↦ hu i hi⟩
    intro i hi
    rw [hPos i hi]
    exact hu i (fun h ↦ hi (hSubset h))
  · rintro ⟨hOuter, hExtra⟩ i hi
    by_cases hG : i ∈ G
    · exact hExtra i hG hi
    · rw [← hPos i hG]
      exact hOuter i hG

variable [Fintype s.Exterior] (v : Interaction) (r reg : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)

local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen

/-- Every positive original unary is on the physical fixed mask. -/
theorem warmTransportOrderedNormalizedUnary_mem_fixedAllowed
    (a : AllHeld) (i : Fin (n + 1)) (x : X) (hx : f i (a, x) ≠ 0) :
    x ∈ allMask a := by
  let z := (M).symm (a.1, fun _ ↦ 0)
  let p := (EA).symm (a, fun _ ↦ 0)
  have hp := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t all hAll a (fun _ ↦ 0)
  have hp' : s.splitRootFreezeRecord F t.root p = (z, a.2) := by
    simpa only [Function.comp_def] using hp
  have hPos (j : s.Active) : s.warmTransportDiagonalPosition t a.2 z j =
      s.warmTransportHeldPosition t all hAll a j := by
    have h := congrArg (fun p ↦ p j 0)
      (s.openRootPhysicalFreezeEnds_diag t a.2 z.1)
    change s.warmTransportDiagonalPosition t a.2 z j =
      s.physicalFreezeEnds ((s.splitRootFreezeRecord F t.root).symm (z, a.2)).1 j 0 at h
    rw [← hp', (s.splitRootFreezeRecord F t.root).symm_apply_apply] at h
    refine h.trans ?_
    simp only [physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior, s.freezePins_eq_exposed,
      warmTransportHeldPosition]
    rfl
  intro j hj
  rw [← hPos j]
  by_contra hBad
  apply hx
  unfold warmTransportOrderedNormalizedUnary deletionNormalizedDensity
  suffices s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen a i x = 0 by
    rw [this, zero_div]
  unfold warmTransportOrderedClosedRouteUnary warmTransportMovingGibbsUnary warmTransportMovingUnary
  rw [ite_eq_right (fun h ↦ hBad (h j hj)), ENNReal.toReal_zero]

omit [Fintype s.Exterior] in
theorem warmTransportPhysicalEdgeTarget_mem_fixedAllowed {N : ℕ} (site : Child N)
    (a : AllHeld) (x : X) (hx : s.warmTransportPhysicalEdgeTarget t all hAll clearance site a x ≠ 0) :
    x ∈ allMask a := by
  by_contra h
  exact hx (by simp [warmTransportPhysicalEdgeTarget, deletionEdgeTargetDensity, deletionNormalizedDensity,
    deletionEdgeTargetSet, h])

end
end BoseEinstein.OpenArmWholePeriodStitch

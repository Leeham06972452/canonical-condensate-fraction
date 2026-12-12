import BoseEinstein.WarmTransportCommonAcceptedSecondMoment
import BoseEinstein.WarmTransportCommonTiltComparison

/-! Reading the common physical subroute kernel from the full accepted tilt. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open GoodSiteRouting MeasureTheory Set
open scoped Classical

open private warmTransportCommonTiltUnary_eq_change from BoseEinstein.WarmTransportCommonTiltComparison

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local irreducible] torusDistance warmTransportOrderedNormalizedUnary warmTransportHeldOfSubroute

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "targets" => s.warmTransportCommonAcceptedTarget t all hAll hFrozen v r reg clearance cap visitors fill
local notation "tilt" => s.warmTransportCommonAcceptedTilt t all hAll hFrozen v r reg clearance cap visitors fill

variable {base level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop} {x y : ℕ → Child base}

/-- In the original physical coordinates the accepted tilt factors into
the common fixed outside weight and the exact local tilted resampling
weight. This equality preserves the threshold sets and the retained
positions outside the chosen route. -/
theorem warmTransportCommonAcceptedTilt_split_eq_physical
    (a : AllHeld) (p : GoodRoutePath Good x y level) (labels : Child (base ^ level) → I)
    (home : I → Child (base ^ level)) (second : Bool) (initial : I) {low : ℝ} (hLow : 0 < low)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels) :
    let ordered := deletionAcceptedOrderedLabels p labels home hValid.2
    let S := deletionOrderedRouteSupport ordered
    let split := deletionOrderedRouteSplit ordered X
    let route := ordered.trans all
    ∀ (hRoute : t.root ∉ deletionOrderedRouteSupport route)
      (out : {i // i ∉ S} → X) (witness u : Fin (p.val.val.length + 1) → X),
    let ER := s.warmTransportOrderedClosedRoute t route hRoute
    let closed := (EA).symm (a, split.symm (out, witness))
    let held := (ER closed).1
    let g := tilt a p labels home second initial low
    let f := fun i z ↦ norm i (a, z)
    let site (e : Fin p.val.val.length) := deletionAcceptedOrderedSites p e.castSucc
    deletionCompleteGibbsWeight bad g (split.symm (out, u)) =
      deletionCompleteGibbsWeight bad (fun i : {j // j ∉ S} ↦ f i) out *
        s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
          site low second (held, u) := by
  intro ordered S split route hRoute out witness u ER closed held g f site
  have hSub : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport all := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hFull : EA closed = (a, split.symm (out, witness)) := (EA).apply_symm_apply _
  have hOuter : s.warmTransportHeldOfSubroute t all hAll route hRoute held = a := by
    have h := congrFun (s.warmTransportHeldOfSubroute_eq_comp t all hAll route hRoute hSub) closed
    change (EA closed).1 = _ at h
    rw [hFull] at h
    exact h.symm
  have hLabel (i : I) : all i ∈ deletionOrderedRouteSupport route ↔ i ∈ S := by
    constructor
    · intro hi
      obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, all.injective hj⟩
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hPos (i : {j // j ∉ S}) : s.warmTransportHeldPosition t route hRoute held (all i) = out i := by
    have h := s.warmTransportHeldPosition_eq t route hRoute held (ER closed).2 (all i)
      (fun hi ↦ i.property ((hLabel i).mp hi))
    rw [ER.symm_apply_apply] at h
    rw [h, ← s.warmTransportOrderedClosedRoute_position t all hAll closed i, hFull]
    exact deletionOrderedRouteSplit_symm_exterior ordered out witness i
  have hMask : deletionRetainedPositionMask S bad out =
      s.warmTransportSubrouteExtraAllowed t all route hRoute clearance held := by
    ext z
    change (∀ i : {j // j ∉ S}, ¬ bad z (out i) ∧ ¬ bad (out i) z) ↔
      ∀ j ∈ deletionOrderedRouteSupport all, j ∉ deletionOrderedRouteSupport route →
        clearance < torusDistance b.side z (s.warmTransportHeldPosition t route hRoute held j)
    constructor
    · intro h j hj hn
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
      let ix : {j // j ∉ S} := ⟨i, fun hi ↦ hn ((hLabel i).mpr hi)⟩
      rw [show s.warmTransportHeldPosition t route hRoute held (all i) = out ix from hPos ix]
      exact lt_of_not_ge (h ix).1
    · intro h i
      have hi := h (all i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (fun hi ↦ i.property ((hLabel i).mp hi))
      rw [hPos i] at hi
      refine ⟨hi.not_ge, ?_⟩
      change ¬torusDistance b.side (out i) z ≤ clearance
      rw [torusDistance_comm b.side (out i) z]
      exact hi.not_ge
  have hOff (i : {j // j ∉ S}) : g i = f i := by
    have h1 := deletionRouteChange1_eq_base_of_notMem ordered f (targets a p labels low) i.property
    have h2 := deletionRouteChange2_eq_base_of_notMem ordered f (targets a p labels low) i.property
    change tilt a p labels home second initial low i = _
    rw [warmTransportCommonAcceptedTilt, dite_eq_left hValid]
    cases second
    · exact h1
    · exact h2
  rw [deletionCompleteGibbsWeight_orderedRouteSplit ordered bad g out u]
  have hOutside : (fun i : {j // j ∉ S} ↦ g i) = (fun i : {j // j ∉ S} ↦ f i) := funext hOff
  rw [hOutside, s.warmTransportCommonTiltWeight_eq_extraMask t all hAll hFrozen v r reg clearance cap visitors
    fill ordered hRoute site hLow, ← hMask]
  congr 2
  funext i
  rw [warmTransportCommonTiltUnary_eq_change s t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
    site low second held i, hOuter]
  change (deletionRetainedPositionMask S bad out).indicator (tilt a p labels home second initial low (ordered i)) = _
  rw [warmTransportCommonAcceptedTilt, dite_eq_left hValid]
  cases second <;> rfl

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.WarmTransportCommonTiltSupported
import BoseEinstein.WarmTransportPhysicalTiltAnchorCaps

/-! The actual dominated physical targets inherit the terminal anchor
clip at both ends of the ordered route. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison
open private warmTransportSubrouteExtraAllowed_eq from BoseEinstein.WarmTransportCommonTiltComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local irreducible] torusDistance warmTransportHeldPosition

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "G" => deletionOrderedRouteSupport all
local notation "R" => ordered.trans all
local notation "H" => deletionOrderedRouteSupport R
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "g" => fun e : Fin m ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site e) (ordered e.castSucc) (ordered e.succ) low
local notation "A" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "fixed" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "Extra" => {i : s.Active // i ∈ G ∧ i ∉ H}
local notation "idx" => s.warmTransportRetainedExtraIndex all ordered

/-- The root deletion loss at either end is the local cubic cost from
the tested anchor cap, for the actual threshold edge weight. -/
theorem warmTransportCommonTiltAnchorFactors_bounds
    (a : Held) (u : Fin (m + 1) → X) (hLow : 0 < low)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r) {M : ℝ}
    (hWitness : let p := (ER).symm (a, u)
      let z := EA p
      ∀ i, raw z.1 i (z.2 i) ≠ 0)
    (hF : ∀ i, Integrable (fun x ↦ f i (outer a, x)) volume ∧
      (∫ x, f i (outer a, x)) = 1 ∧ ∀ x, f i (outer a, x) ≤ M)
    (y : Fin m → X) (hy : deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (g i (outer a))) y ≠ 0) :
    let ε := M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
    deletionRouteAnchorFactor volume bad (fixed a) (fun x ↦ f (ordered 0) (outer a, x)) y ∈ Icc (1 - ε) 1 ∧
      deletionRouteAnchorFactor volume bad (fixed a) (fun x ↦ f (ordered (Fin.last m)) (outer a, x)) y ∈ Icc (1 - ε) 1 := by
  intro ε
  let p := (ER).symm (a, u)
  let z := EA p
  have hSub : H ⊆ G := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hOut : z.1 = outer a := s.warmTransportHeldOfSubroute_eq t all hAll R hRoute hSub a u
  let ext (i : Extra) := s.warmTransportHeldPosition t R hRoute a i.val
  let anchor := A (outer a)
  have hExt (i : Extra) : torusDistance b.side (anchor (idx i)) (ext i) ≤ 6 * r := by
    have h := s.warmTransportHeldPosition_extra_support t all hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill a u hWitness i
    change torusDistance b.side (A z.1 (idx i)) (ext i) ≤ 6 * r at h
    simpa only [hOut] using h
  have hSupport (i : Fin (n + 1)) (x : X) (hx : f i (outer a, x) ≠ 0) :
      torusDistance b.side (anchor i) x ≤ 6 * r := by
    apply s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero t all hAll hFrozen
      v r reg clearance cap visitors fill (outer a) i x
    intro h
    exact hx (by change raw (outer a) i x / _ = 0; rw [h, zero_div])
  have hEdge (i : Fin m) :
      torusDistance b.side (anchor (ordered i.castSucc)) (y i) ≤ 6 * r ∧
        torusDistance b.side (anchor (ordered i.succ)) (y i) ≤ 6 * r := by
    have hz := nonzero_of_deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (g i (outer a))) y hy i
    exact s.warmTransportCommonEdgeTarget_support t all hAll hFrozen v r reg clearance cap visitors fill
      (site i) (ordered i.castSucc) (ordered i.succ) hLow (outer a) (y i)
      (fun h ↦ hz (by simp [indicator_apply, h]))
  have hNZ (i : Fin (m + 1)) : raw (outer a) (ordered i) (z.2 (ordered i)) ≠ 0 :=
    hOut ▸ hWitness (ordered i)
  have h₁ := s.card_warmTransportPhysicalRouteSurvivingAnchors_le t all hAll hFrozen ordered
    v r reg clearance cap visitors fill (outer a) 0 (z.2 (ordered 0)) (hNZ 0) (Fin.succEmb m) (hs.trans hsr)
  have h₂ := s.card_warmTransportPhysicalRouteSurvivingAnchors_le t all hAll hFrozen ordered
    v r reg clearance cap visitors fill (outer a) (Fin.last m) (z.2 (ordered (Fin.last m)))
    (hNZ (Fin.last m)) Fin.castSuccEmb (hs.trans hsr)
  have hNonneg (i : Fin (n + 1)) (x : X) := s.warmTransportOrderedNormalizedUnary_nonneg t all hAll hFrozen
    v r reg clearance cap visitors fill i (outer a, x)
  have hFix := warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a
  rw [hFix]
  exact ⟨deletionRouteAnchorFactor_torus_bounds b.side ext y (anchor (ordered 0))
    (Sum.elim (anchor ∘ idx) (fun i ↦ anchor (ordered i.succ))) hs hsr
    (hF (ordered 0)).1 (hF (ordered 0)).2.1 (hNonneg (ordered 0)) (hF (ordered 0)).2.2
    (hSupport (ordered 0)) (Sum.rec hExt (fun i ↦ (hEdge i).2)) h₁,
    deletionRouteAnchorFactor_torus_bounds b.side ext y (anchor (ordered (Fin.last m)))
      (Sum.elim (anchor ∘ idx) (fun i ↦ anchor (ordered i.castSucc))) hs hsr
      (hF (ordered (Fin.last m))).1 (hF (ordered (Fin.last m))).2.1 (hNonneg (ordered (Fin.last m)))
      (hF (ordered (Fin.last m))).2.2 (hSupport (ordered (Fin.last m))) (Sum.rec hExt (fun i ↦ (hEdge i).1)) h₂⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

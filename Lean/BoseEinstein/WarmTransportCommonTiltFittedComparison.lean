import BoseEinstein.WarmTransportCommonHeldEdgeVolume
import BoseEinstein.WarmTransportCommonTiltPhysicalComparison
import BoseEinstein.WarmTransportCommonEdgeFittedVolume
import BoseEinstein.WarmTransportPhysicalSubrouteWitness

/-! The complete local physical comparison of the two actual warm
tilted resampling kernels after their respective endpoint deletions. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportReroot_anchor_eq from BoseEinstein.WarmTransportHeldUnaryFittedReroot
open private integrable_warmTransportHeldUnary warmTransportHeldUnary_integral_pos
  from BoseEinstein.WarmTransportHeldUnaryMarginal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
attribute [local irreducible] torusDistance warmTransportOrderedNormalizedUnary warmTransportCommonEdgeTarget
  warmTransportHeldOfSubroute

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m ↪ Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "domain" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "g" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "W" => s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "fixed" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "fine" => s.warmTransportHeldFixedAllowed t R hRoute clearance
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
local notation "e₀" => @deletionRouteSplitFirst X _ m
local notation "e₁" => @deletionRouteSplitLast X _ m

local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport all
local notation "routeWeight" => s.warmTransportOrderedClosedRouteWeight t R hRoute v r reg clearance cap visitors fill
local notation "coarseVol" => Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure X))
local notation "A" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "reroot" => s.warmTransportHeldFreeRoot t all hFrozen

/-- A positive fitted completion of the original retained stratum supplies
the geometric volumes and all normalization inputs for both endpoint tilts. -/
theorem warmTransportCommonTilt_physical_estimates_of_fitted
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (a : Held) (u : Fin (m + 1) → X) (q : ℝ) {sites : Set X}
    (hEvent : outer a ∈ s.warmTransportClosedRetainedHeldEvent t all hAll r sites)
    (hN : 0 < N) (hWidth : r = torusMeshWidth b.side N) (hLow : 0 < low)
    (hPermitted : s.WarmTransportPermittedRouteLower all v r reg clearance cap visitors fill N low)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hsSmall : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side N)
    (hCountSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    {M : ℝ} (hM : ∀ i x, f i (outer a, x) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw (outer a)) u ∂coarseVol)
    (hPos : routeWeight q (a, u) ≠ 0)
    (hFit : ∀ i,
      let obs := (s.splitRootFreezeRecord F (all i) ((ER).symm (a, u))).1
      s.OpenRootFrozenPiecePinsFit (reroot hSelected i) 0 0 r reg clearance cap visitors fill obs)
    (hHome : ∀ e : Fin m,
      let home i := torusRouteHome b.side hN (A (outer a) i)
      home (ordered e.castSucc) = site e ∧ (periodicGrid N).Adj (home (ordered e.succ)) (site e)) :
    let ε := M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
    ε < 1 →
      (∀ second, 0 < ∫ u, W second (a, u) ∂ρ) ∧
      (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
        deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
  intro ε hε
  let p := (ER).symm (a, u)
  let z := EA p
  let obs (i : Fin (n + 1)) := s.splitRootFreezeRecord F (all i) p
  let home (i : Fin (n + 1)) := torusRouteHome b.side hN (A (outer a) i)
  have hSub : deletionOrderedRouteSupport R ⊆ G := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hOut : z.1 = outer a := s.warmTransportHeldOfSubroute_eq t all hAll R hRoute hSub a u
  have hStratum : s.warmTransportRetainedMovingSet t r sites p.1.1 = G := by
    have h := s.preimage_warmTransportClosedRetainedHeldEvent t all hAll r sites
    exact show p ∈ {z | s.warmTransportRetainedMovingSet t r sites z.1.1 = G} from by
      rw [h]
      change z.1 ∈ s.warmTransportClosedRetainedHeldEvent t all hAll r sites
      rw [hOut]
      exact hEvent
  have hAnchor (i : Fin (n + 1)) (d : Fin 2) :
      s.rootRecordAnchor (reroot hSelected i) d (obs i).1 =
        s.observedFreezeAnchor F p.1.1 ⟨(all i, d), (reroot hSelected i).root_unfrozen⟩ :=
    warmTransportReroot_anchor_eq s t all hFrozen hSelected p i d
  have hAnchor₀ (i : Fin (n + 1)) : s.rootRecordAnchor (reroot hSelected i) 0 (obs i).1 = A (outer a) i := by
    rw [hAnchor i 0]
    have h := s.warmTransportOrderedIncomingAnchor_eq_physical t all hAll hFrozen z.1 z.2 i
    change _ = s.observedFreezeAnchor F ((EA).symm (EA p)).1.1
      ⟨(all i, 0), (reroot hSelected i).root_unfrozen⟩ at h
    rw [(EA).symm_apply_apply, hOut] at h
    exact h.symm
  have hChord (i : Fin (n + 1)) :
      torusDistance b.side (s.rootRecordAnchor (reroot hSelected i) 0 (obs i).1)
        (s.rootRecordAnchor (reroot hSelected i) 1 (obs i).1) ≤ r := by
    have hi : all i ∈ s.warmTransportRetainedMovingSet t r sites p.1.1 :=
      hStratum.symm ▸ (deletionOrderedRouteLabels all i).property
    obtain ⟨_, _, _, _, hClose⟩ := (Finset.mem_filter.mp hi).2
    simpa only [hAnchor] using hClose
  have hClosed : (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection p).toReal ≠ 0 := by
    rw [← s.warmTransportOrderedClosedRouteWeight_eq_closedDensity t R hRoute v r reg clearance cap visitors fill p q]
    change routeWeight q ((ER) ((ER).symm (a, u))) ≠ 0
    rw [(ER).apply_symm_apply]
    exact hPos
  have hDiag (i : Fin (n + 1)) :
      (s.openRootPositiveBranchWeight (reroot hSelected i) v (obs i).2 (obs i).2 r reg clearance cap visitors
        fill q (reroot hSelected i).selection (obs i).1).toReal ≠ 0 := by
    rw [s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill
      (reroot hSelected i) p q]
    exact hClosed
  have hRawInt (i : Fin (n + 1)) : 0 < ∫ x, raw (outer a) i x :=
    warmTransportHeldUnary_integral_pos s t all hAll hFrozen v r reg clearance cap visitors fill (outer a) i hPart
  have hF (i : Fin (n + 1)) : Integrable (fun x ↦ f i (outer a, x)) volume ∧
      (∫ x, f i (outer a, x)) = 1 ∧ ∀ x, f i (outer a, x) ≤ M := by
    unfold warmTransportOrderedNormalizedUnary deletionNormalizedDensity
    change Integrable (fun x ↦ raw (outer a) i x / (∫ y, raw (outer a) i y)) volume ∧
      (∫ x, raw (outer a) i x / (∫ y, raw (outer a) i y)) = 1 ∧ _
    refine ⟨(integrable_warmTransportHeldUnary s t all hAll hFrozen v r reg clearance cap visitors fill
      (outer a) i).div_const _, ?_, ?_⟩
    · rw [integral_div, div_self (hRawInt i).ne']
    · simpa only [warmTransportOrderedNormalizedUnary, deletionNormalizedDensity] using hM i
  let label (e : Fin m) (d : Fin 2) := ordered (if d = 0 then e.castSucc else e.succ)
  have hEdgeHome (e : Fin m) (d : Fin 2) : home (label e d) = site e ∨ (periodicGrid N).Adj (home (label e d)) (site e) := by
    fin_cases d
    · exact Or.inl (hHome e).1
    · exact Or.inr (hHome e).2
  have hOn (i : Fin (n + 1)) : s.rootRecordAnchor (reroot hSelected i) 0 (obs i).1 ∈ torusMeshCell b.side (home i) := by
    rw [hAnchor₀]
    exact mem_torusRouteHome _ hN _
  have hNear (e : Fin m) (d : Fin 2) (x : X) (hx : x ∈ torusMeshCell b.side (site e)) :
      torusDistance b.side (A (outer a) (label e d)) x ≤ 6 * r := by
    have h := (retainedAnchors_distance_le_of_mem_home_or_face b.side hN (hOn (label e d)) hx
      (hEdgeHome e d) (hWidth ▸ hChord (label e d))).1
    rw [hAnchor₀] at h
    have hr : 0 ≤ r := hs.trans hsr
    linarith only [hWidth, h, hr]
  have hFitted (e : Fin m) := s.warmTransportCommonEdgeAllowed_fitted_volume t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill hSelected a u q low (site e) e hN hWidth hs hsr hCountSmall (hNear e) hClosed
    (fun d ↦ hFit (label e d))
  have hVolumeCore (e : Fin m) : r ^ 3 / 2 ≤ (volume : Measure X).real (domain e (outer a)) ∧
      0 < (volume : Measure X) (torusTrimmedMeshCell b.side (site e) (1 / 4) ∩ fine a ∩ domain e (outer a)) := by
    apply hFitted e
    intro d x hx hAllowed
    let i := label e d
    have hEq := s.warmTransportOrderedUnary_eq_rerooted_fixed t all hAll hFrozen v r reg clearance cap visitors
      fill hSelected z.1 z.2 i
    change raw z.1 i = s.warmRootFixedUnaryWeight (reroot hSelected i) v r reg clearance cap visitors fill
      (Finset.univ \ G) (s.splitRootFreezeRecord F (all i) ((EA).symm (EA p))).1 at hEq
    rw [(EA).symm_apply_apply, hOut] at hEq
    exact hPermitted (reroot hSelected i) (deletionOrderedRouteLabels all i).property (home i) (site e)
      (hEdgeHome e d) (obs i).1 (obs i).2 q (hOn i) (hChord i) (hFit i) (hDiag i)
      (hEq ▸ hRawInt i) x hx hAllowed
  exact s.warmTransportCommonTilt_physical_estimates t all hAll hFrozen ordered hRoute v r reg clearance cap
    visitors fill site low a u hN hLow hs hsr hsSmall
    (s.warmTransportPhysicalSubroute_witnessSupportsOriginal t R hRoute v r reg clearance cap visitors fill
      all hAll hFrozen hSelected a u q hPos)
    hF (fun e ↦ hWidth ▸ (hVolumeCore e).1) (fun e ↦ (hVolumeCore e).2) hε

end
end BoseEinstein.OpenArmWholePeriodStitch



import BoseEinstein.WarmTransportCommonTiltFittedComparison
import BoseEinstein.WarmTransportFineCoarseSupport

/-! The original fine atom inherits fitted reroot and coarse geometric tests. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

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

local notation "E" => s.WarmTransportOrderedHeld t all hAll
local notation "νHeld" => s.warmTransportOrderedHeldMeasure t R hRoute
local notation "projection" => s.warmTransportFineHeldProjection t all hAll R hRoute
local notation "event[" sites "]" => s.warmTransportClosedRetainedHeldEvent t all hAll r sites

/-- A route atom absolutely continuous under the true fine Gibbs exterior
has both positive tilted partitions and the physical projected L¹ bound.
The coarse homes are checked only on the accepted atom measure. -/
theorem warmTransportCommonTilt_physical_estimates_ae_fine
    (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (q : ℝ) {sites : Set X} (hN : 0 < N) (hWidth : r = torusMeshWidth b.side N)
    (hLow : 0 < low) (hPermitted : s.WarmTransportPermittedRouteLower all v r reg clearance cap visitors fill N low)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hsSmall : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side N)
    (hCountSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    (μ : Measure E) [SFinite μ] (κ : Kernel E (Fin (n + 1) → X)) [IsMarkovKernel κ] {M : ℝ}
    (hCoarse : ∀ᵐ a ∂μ,
      a ∈ event[sites] ∧
      (∀ i x, f i (a, x) ≤ M) ∧
      (0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂coarseVol) ∧
      ∀ e : Fin m,
        let home i := torusRouteHome b.side hN (A a i)
        home (ordered e.castSucc) = site e ∧ (periodicGrid N).Adj (home (ordered e.succ)) (site e))
    (hAC : (projection κ ∘ₘ μ) ≪ deletionExteriorMeasure νHeld ρ (routeWeight q)) :
    let ε := M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
    ε < 1 →
    ∀ᵐ a ∂(projection κ ∘ₘ μ),
      (∀ second, 0 < ∫ u, W second (a, u) ∂ρ) ∧
      (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
        deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
  intro ε hε
  have hSub : deletionOrderedRouteSupport R ⊆ G := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hCoarse' := s.ae_warmTransportFineHeldProjection_of_coarse t all hAll R hRoute
    hSub μ κ (fun _ ↦ 1) hCoarse
  rw [show (fun _ : E ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at hCoarse'
  have hFit := s.ae_warmTransportPhysicalSubroute_exists_fitted_retained_reroots t all R hRoute
    hFrozen (hFrozen.mono_left hSub) v r reg clearance cap visitors fill hSelected q 1
  rw [withDensity_one] at hFit
  filter_upwards [hCoarse', hAC.ae_le hFit] with a ha hf
  obtain ⟨hEvent, hM, hPart, hHome⟩ := ha
  obtain ⟨u, hPos, hPin⟩ := hf
  exact s.warmTransportCommonTilt_physical_estimates_of_fitted t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill site low hSelected a u q hEvent hN hWidth hLow hPermitted
    hs hsr hsSmall hCountSmall hM hPart hPos hPin hHome hε

end
end BoseEinstein.OpenArmWholePeriodStitch



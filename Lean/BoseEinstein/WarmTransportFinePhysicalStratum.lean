import BoseEinstein.WarmTransportFineAcceptedAssembly
import BoseEinstein.WarmTransportRetainedClosedStratum

/-! # Fine route coordinates on the original retained Gibbs stratum -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRetained : t.root ∉ deletionOrderedRouteSupport retained)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)

local notation "X" => Torus b.side
local notation "E" => s.WarmTransportOrderedHeld t retained hRetained
local notation "EA" => s.warmTransportOrderedClosedRoute t retained hRetained
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "coarsen" => s.warmTransportHeldOfSubroute t retained hRetained route hRoute

/-- Keep the finer ordered route exterior in a draw from the coarse Gibbs conditional. -/
def warmTransportFineHeldProjection (κ : Kernel E (Fin (n + 1) → X)) :
    Kernel E (s.WarmTransportOrderedHeld t route hRoute) :=
  deletionFineHeldKernel κ (Prod.fst ∘ ER ∘ (EA).symm)

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "C" => s.PhysicalFreezeBranchRecord t.frozen
local notation "ν" => s.warmTransportOrderedHeldMeasure t route hRoute
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "w" => s.warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill q t.selection
local notation "B" sites => s.warmTransportClosedRetainedHeldEvent t retained hRetained r sites

set_option maxHeartbeats 1200000 in
/-- On an actual retained stratum, the fine exterior after an accepted
route atom has the original Gibbs marginal restricted to that stratum
and reweighted by the original coarse acceptance probability. -/
theorem warmTransportFineHeldProjection_comp_retained
    (hSubset : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport retained)
    (hFrozen : Disjoint (deletionOrderedRouteSupport route) t.frozen)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (μ : Measure E) [SFinite μ] (κ : Kernel E (Fin (n + 1) → X)) [IsSFiniteKernel κ]
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    let P := ((closed q) univ)⁻¹ • closed q
    (P.restrict {z : C | s.warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport retained}).map EA = μ ⊗ₘ κ →
    s.warmTransportFineHeldProjection t retained hRetained route hRoute κ ∘ₘ μ.withDensity g =
      ((deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen) := by
  intro P hCoarse
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hf := s.measurable_warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill q
  have hf₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t route hRoute v r reg clearance cap visitors fill q
  have hFineLaw : P.map (Prod.fst ∘ ER) = deletionExteriorMeasure ν ρ (w q) := by
    rw [← Measure.map_map measurable_fst (ER).measurable,
      s.map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute t route hRoute
        v r reg clearance cap visitors fill hFrozen hq hq₁]
    exact deletionExteriorMeasure_compProd_map_fst ν ρ hf hf₀
      (deletionExteriorMeasure_ae_partition_pos ν ρ hf hf₀)
  have hFactor := s.warmTransportHeldOfSubroute_eq_comp t retained hRetained route hRoute hSubset
  rw [s.preimage_warmTransportClosedRetainedHeldEvent t retained hRetained r sites] at hCoarse
  exact deletionFineHeldKernel_comp_restrict_withDensity P EA μ κ (B sites)
    (s.measurableSet_warmTransportClosedRetainedHeldEvent t retained hRetained r sites hSites)
    hCoarse (Prod.fst ∘ ER) coarsen (ER).measurable.fst
    (s.measurable_warmTransportHeldOfSubroute t retained hRetained route hRoute)
    hFactor _ hFineLaw g hg

end
end BoseEinstein.OpenArmWholePeriodStitch

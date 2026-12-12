import BoseEinstein.WarmTransportFinePhysicalStratum
import BoseEinstein.WarmTransportCommonTiltFineVariation

/-! The fine projection of a crossed Gibbs atom retains its raw physical mass. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRetained : t.root ∉ deletionOrderedRouteSupport retained)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "E" => s.WarmTransportOrderedHeld t retained hRetained
local notation "EA" => s.warmTransportOrderedClosedRoute t retained hRetained
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "H" => s.WarmTransportOrderedHeld t route hRoute
local notation "C" => s.PhysicalFreezeBranchRecord t.frozen
local notation "coarsen" => s.warmTransportHeldOfSubroute t retained hRetained route hRoute
local notation "ν" => s.warmTransportOrderedHeldMeasure t route hRoute
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "w" => s.warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill q t.selection
local notation "B" sites => s.warmTransportClosedRetainedHeldEvent t retained hRetained r sites

/-- Project a raw retained closed fibre with its original coarse atom weight. -/
theorem warmTransportFineHeldProjection_comp_raw_retained
    (hSubset : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport retained)
    (hFrozen : Disjoint (deletionOrderedRouteSupport route) t.frozen)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (μ : Measure E) [SFinite μ] (κ : Kernel E (Fin (n + 1) → X)) [IsSFiniteKernel κ]
    (g : E → ℝ≥0∞) (hg : Measurable g) (hFinite : IsFiniteMeasure (closed q)) :
    ((closed q).restrict {z : C | s.warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport retained}).map EA = μ ⊗ₘ κ →
    s.warmTransportFineHeldProjection t retained hRetained route hRoute κ ∘ₘ μ.withDensity g =
      (((closed q) univ • deletionExteriorMeasure ν ρ (w q)).restrict
        (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen) := by
  intro hCoarse
  let P := closed q
  let _ : IsFiniteMeasure P := hFinite
  let m := P univ
  let P' := m⁻¹ • P
  let ξ := deletionExteriorMeasure ν ρ (w q)
  let fine : C → H := Prod.fst ∘ ER
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hf := s.measurable_warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill q
  have hf₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t route hRoute v r reg clearance cap visitors fill q
  have hMeas : Measurable fine := (ER).measurable.fst
  have hNormalized : P'.map fine = ξ := by
    change P'.map (Prod.fst ∘ ER) = ξ
    rw [← Measure.map_map measurable_fst (ER).measurable,
      s.map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute t route hRoute
        v r reg clearance cap visitors fill hFrozen hq hq₁]
    exact deletionExteriorMeasure_compProd_map_fst ν ρ hf hf₀
      (deletionExteriorMeasure_ae_partition_pos ν ρ hf hf₀)
  have hMass : m • P' = P := by
    by_cases hm : m = 0
    · rw [hm, zero_smul]
      exact (Measure.measure_univ_eq_zero.mp hm).symm
    · rw [show P' = m⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel hm (measure_ne_top P univ), one_smul]
  have hFineLaw : P.map fine = m • ξ := by
    rw [← hNormalized, ← Measure.map_smul _ hMeas.aemeasurable, hMass]
  have hFactor := s.warmTransportHeldOfSubroute_eq_comp t retained hRetained route hRoute hSubset
  rw [s.preimage_warmTransportClosedRetainedHeldEvent t retained hRetained r sites] at hCoarse
  exact deletionFineHeldKernel_comp_restrict_withDensity P EA μ κ (B sites)
    (s.measurableSet_warmTransportClosedRetainedHeldEvent t retained hRetained r sites hSites)
    hCoarse fine coarsen hMeas (s.measurable_warmTransportHeldOfSubroute t retained hRetained route hRoute)
    hFactor _ hFineLaw g hg

end
end BoseEinstein.OpenArmWholePeriodStitch



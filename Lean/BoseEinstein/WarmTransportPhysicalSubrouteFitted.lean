import BoseEinstein.WarmTransportPhysicalTiltFixedCaps
import BoseEinstein.WarmTransportPhysicalTiltPartitionBounds

/-! The actual fine held marginal admits a positive fitted physical
representative after reopening any of the originally retained names. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (route : Fin (m + 1) ↪ s.Active)
  (hRoute : t.root ∉ deletionOrderedRouteSupport route)
  (hFrozenAll : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (hFrozenRoute : Disjoint (deletionOrderedRouteSupport route) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t route hRoute
local notation "Pos" => Fin (m + 1) → X
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "νHeld" => s.warmTransportOrderedHeldMeasure t route hRoute
local notation "w" => s.warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill
local notation "E" => s.warmTransportOrderedClosedRoute t route hRoute
local notation "prior" => s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ s.liftedFreezeArmKernel j.val)

include hFrozenRoute in
/-- The fine held law preserves a fitted positive representative of the
original closed branch for every retained reroot at once. The property also
holds after multiplying the exterior by the measured route-atom weight. -/
theorem ae_warmTransportPhysicalSubroute_exists_fitted_retained_reroots
    (hSelectedAll : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ deletionOrderedRouteSupport all)
    (q : ℝ) (ζ : Held → ℝ≥0∞) :
    ∀ᵐ a ∂((deletionExteriorMeasure νHeld ρ (w q)).withDensity ζ), ∃ u : Pos,
      w q (a, u) ≠ 0 ∧ ∀ i : Fin (n + 1),
        let t' := s.warmTransportHeldFreeRoot t all hFrozenAll hSelectedAll i
        let z := (s.splitRootFreezeRecord F (all i) ((E).symm (a, u))).1
        s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z := by
  have hFit : ∀ᵐ p : C ∂prior, ∀ i : Fin (n + 1),
      let t' := s.warmTransportHeldFreeRoot t all hFrozenAll hSelectedAll i
      let z := (s.splitRootFreezeRecord F (all i) p).1
      s.OpenRootFrozenPiecePinsFit t' 0 0 r reg clearance cap visitors fill z := by
    rw [ae_all_iff]
    intro i
    let t' := s.warmTransportHeldFreeRoot t all hFrozenAll hSelectedAll i
    let ν' := s.rootRemovedFreezeRecordMeasure F (all i)
    have hPrior := s.rootRemovedFreezeRecordMeasure_frozenPiecePins_fit_ae t' 0 0 r reg clearance cap visitors fill
    have hProd := (Measure.quasiMeasurePreserving_fst (μ := ν') (ν := (volume : Measure X))).ae hPrior
    exact (s.measurePreserving_splitRootFreezeRecord F (all i) t'.root_unfrozen).quasiMeasurePreserving.ae hProd
  have hRouteLaw := (s.measurePreserving_warmTransportOrderedClosedRoute t route hRoute hFrozenRoute).symm E
  have hFit' := Measure.ae_ae_of_ae_prod (hRouteLaw.quasiMeasurePreserving.ae hFit)
  let ν₀ := deletionExteriorMeasure νHeld ρ (w q)
  have hAC : ν₀ ≪ νHeld := withDensity_absolutelyContinuous _ _
  have hTilt : ν₀.withDensity ζ ≪ ν₀ := withDensity_absolutelyContinuous _ _
  have hW := s.measurable_warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill q
  have hW₀ := s.warmTransportOrderedClosedRouteWeight_nonneg t route hRoute v r reg clearance cap visitors fill q
  have hPos := deletionExteriorMeasure_ae_partition_pos νHeld ρ hW hW₀
  filter_upwards [hTilt.ae_le (hAC.ae_le hFit'), hTilt.ae_le hPos] with a ha hPos
  by_contra hn
  apply hPos.ne'
  have hZero : (fun u ↦ w q (a, u)) =ᵐ[ρ] 0 := by
    filter_upwards [ha] with u hu
    exact not_ne_iff.mp (fun hNZ ↦ hn ⟨u, hNZ, hu⟩)
  simpa using integral_congr_ae hZero

end
end BoseEinstein.OpenArmWholePeriodStitch

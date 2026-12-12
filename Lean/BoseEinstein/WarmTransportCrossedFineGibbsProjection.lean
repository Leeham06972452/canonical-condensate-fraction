import BoseEinstein.WarmTransportCrossedHeldGibbsVersion
import BoseEinstein.WarmTransportFineRawPhysicalStratum

/-! The raw crossed retained fibre in its physical fine route coordinates. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => @WholePeriodCanonicalRawBranch.stitch b T k p
local notation "t" => @WholePeriodCanonicalRawBranch.tag b T k p
local notation "reserved" => @WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor b T k p
local notation "Index" => @WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex b T k p
local notation "X" => Torus b.side

open private warmTransportCrossedHeld_support from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  (j : WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p)

local notation "rep" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p (rep).1 (rep).2
local notation "active" => @WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p (rep).1 (rep).2
local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p (rep).1 (rep).2 reserved
local notation "all" => @WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder b T k p j
local notation "hAll" => @WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder_noReserve b T k p j
local notation "markAll" => Function.Embedding.trans all active
local notation "hRootAll" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem
  b T k p (rep).1 (rep).2 (j.val.card - 1) all reserved hAll
local notation "H" => @OpenArmWholePeriodStitch.WarmTransportOrderedHeld b k (j.val.card - 1)
  st tag markAll hRootAll
local notation "fill" => (s).canonicalFreezeFill (t).root
local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p (rep).1 (rep).2 q
local notation "μ[" q "," sites "]" => p.warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors q sites j
local notation "κ[" hq "," hq₁ "," hSites "]" => p.warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j
local notation "B" sites => (st).warmTransportClosedRetainedHeldEvent tag markAll hRootAll r sites

variable (ordered : Fin (m + 1) ↪ Fin (j.val.card - 1 + 1))

local notation "route" => ordered.trans all
local notation "hRoute" => (fun ⟨i, h⟩ ↦ hAll ⟨ordered i, h⟩ : reserved ∉ Set.range route)
local notation "markRoute" => (route).trans active
local notation "hRootRoute" => p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2 route reserved hRoute
local notation "project" => @OpenArmWholePeriodStitch.warmTransportFineHeldProjection b k (j.val.card - 1) m
  st tag markAll hRootAll markRoute hRootRoute
local notation "coarsen" => (st).warmTransportHeldOfSubroute tag markAll hRootAll markRoute hRootRoute
local notation "Fine" => (st).WarmTransportOrderedHeld tag markRoute hRootRoute
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => (st).warmTransportOrderedHeldMeasure tag markRoute hRootRoute
local notation "w" q => (st).warmTransportOrderedClosedRouteWeight tag markRoute hRootRoute v r reg clearance cap visitors fill q

/-- The fine Gibbs measure of a weighted atom uses the original raw crossed
mass and the original retained-stratum restriction. -/
theorem warmTransportCrossedHeldGibbsKernel_fineProjection_comp_withDensity
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (g : H → ℝ≥0∞) (hg : Measurable g) :
    let Q : Kernel H Fine := project κ[hq,hq₁,hSites]
    Q ∘ₘ μ[q,sites].withDensity g =
      ((P[q] univ • deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity
        (g ∘ coarsen) := by
  intro Q
  let hFinite := p.isFiniteMeasure_warmTransportCrossedHeldSource cross v r reg clearance cap visitors hq hq₁
  let _ : IsFiniteMeasure μ[q,sites] := p.isFiniteMeasure_warmTransportCrossedHeldFibreMeasure
    cross v r reg clearance cap visitors hq hq₁ sites j
  have hSubset : deletionOrderedRouteSupport markRoute ⊆ deletionOrderedRouteSupport markAll := by
    intro i hi
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨ordered l, Finset.mem_univ _, rfl⟩
  have hFrozen := (p.warmTransportCrossedRouteSupport (rep).1 (rep).2 route).1
  have hRaw := wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p
    (rep).1 (rep).2 q
  have hCoarse := (p.exists_markov_warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors
    hq hq₁ hSites j).choose_spec.2.2
  let C := (st).PhysicalFreezeBranchRecord (tag).frozen
  let S : Set C := (st).warmTransportClosedRetainedStratum tag r sites (j.val.map active)
  let S' : Set C := {z | (st).warmTransportRetainedMovingSet tag r sites z.1.1 = deletionOrderedRouteSupport markAll}
  let EC := (st).warmTransportOrderedClosedRoute tag markAll hRootAll
  let Qraw : Measure C := (st).warmTransportPhysicalClosedRecordLaw (tag).frozen v r reg clearance
    cap visitors fill q (tag).selection
  have hS : S' = S := by
    unfold S S'
    rw [← warmTransportCrossedHeld_support p cross j]
    rfl
  have hLeft : (Qraw.restrict S').map EC = ((P[q]).restrict S).map EC := by
    have hRaw' : P[q] = Qraw := hRaw
    rw [← hRaw', hS]
    rfl
  have hProjected := (st).warmTransportFineHeldProjection_comp_raw_retained tag markAll hRootAll markRoute hRootRoute
    v r reg clearance cap visitors fill hSubset hFrozen hq hq₁ hSites μ[q,sites] κ[hq,hq₁,hSites]
    g hg (hRaw ▸ hFinite) (hLeft.trans hCoarse)
  exact hProjected.trans (congrArg (fun c : ℝ≥0∞ ↦
    ((c • deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen))
    (congrArg (fun M : Measure C ↦ M univ) hRaw).symm)

end
end BoseEinstein.WholePeriodCanonicalRawBranch









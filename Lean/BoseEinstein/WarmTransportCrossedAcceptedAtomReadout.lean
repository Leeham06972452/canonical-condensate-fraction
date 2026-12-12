import BoseEinstein.WarmTransportCommonTiltNamedReadout
import BoseEinstein.WarmTransportAcceptedRoutePhysicalReadout
import BoseEinstein.WarmTransportRoundedNamedMargin

/-! Pointwise identity of the crossed warm named readout on one accepted atom. -/
namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000

variable {b : Box} {T : Temperature} {k n m N : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "orig" => WholePeriodCanonicalRawBranch.stitch p
local notation "origTag" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k (orig) (origTag)
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k (orig) (origTag)
local notation "Y" => (orig).RootRemovedFreezeRecord F root

variable (cross : CanonicalAvailableAnchors (WholePeriodCanonicalRawBranch.recorded p) p.1 ≃
      CanonicalAvailableAnchors (WholePeriodCanonicalRawBranch.recorded p) p.2.1)
  (all : Fin (n + 1) ↪ CanonicalAvailableAnchors (WholePeriodCanonicalRawBranch.recorded p) p.1)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (j : CanonicalAvailableAnchors (WholePeriodCanonicalRawBranch.recorded p) p.1) (hj : j ∉ Set.range all)

local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p (base).1 (base).2
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p (base).1 (base).2
local notation "tag" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p (base).1 (base).2 j
local notation "route" => ordered.trans all
local notation "markAll" => all.trans (active)
local notation "markRoute" => (route).trans (active)
local notation "hAll" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p (base).1 (base).2 all j hj

include hj in
private theorem warmTransportCrossedCommonTilt_outside : j ∉ Set.range route := by
  rintro ⟨i, hi⟩
  exact hj ⟨ordered i, hi⟩

local notation "hjR" => warmTransportCrossedCommonTilt_outside p all ordered j hj
local notation "hRoute" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p (base).1 (base).2 route j hjR
local notation "Held" => (st).WarmTransportOrderedHeld tag markRoute hRoute
local notation "X" => Torus b.side
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))

variable (hFrozen : Disjoint (deletionOrderedRouteSupport (all.trans
      (p.warmTransportCrossedFreeMark (p.warmTransportCrossedOrbitRepresentative cross).1
        (p.warmTransportCrossedOrbitRepresentative cross).2)))
    (p.warmTransportCrossedAuxiliaryTag (p.warmTransportCrossedOrbitRepresentative cross).1
      (p.warmTransportCrossedOrbitRepresentative cross).2 j).frozen)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : (WholePeriodCanonicalRawBranch.crossedStitch p (p.warmTransportCrossedOrbitRepresentative cross).1
    (p.warmTransportCrossedOrbitRepresentative cross).2).FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "W" => (st).warmTransportCommonTiltWeight tag markAll hAll hFrozen ordered hRoute
  v r reg clearance cap visitors fill site low
local notation "physical" => (st).warmTransportCommonTiltMarkovReadout tag markAll hAll hFrozen ordered hRoute
  v r reg clearance cap visitors fill site low
local notation "endIndex" => fun second : Bool ↦ if second then Fin.last m else (0 : Fin (m + 1))

local notation "Coarse" => (st).WarmTransportOrderedHeld tag markAll hAll
local notation "EC" => (st).warmTransportOrderedClosedRoute tag markAll hAll
local notation "ER" => (st).warmTransportOrderedClosedRoute tag markRoute hRoute
local notation "named" => p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
  v r reg clearance cap visitors fill site low

include p cross all ordered j hj

/-- A positive accepted atom yields the same named law whether its
likelihood changes the full held Gibbs section or its physical kernel
changes the selected fine route. -/
theorem warmTransportCrossedAcceptedAtomReadout_eq_likelihood
    (a : Coarse) (κ : Kernel Coarse (Fin (n + 1) → X)) [IsMarkovKernel κ]
    (Q : Measure (Fin (n + 1) → X)) (second : Bool) :
    let terminal := ordered (endIndex second)
    let projection := (st).warmTransportFineHeldProjection tag markAll hAll markRoute hRoute κ
    let ξ := projection a
    let μ := Q.map (fun u ↦ (EC).symm (a, u))
    μ.map ER = ξ ⊗ₘ deletionExteriorConditional ρ (W second) →
    (∀ᵐ z ∂ξ, 0 < ∫ u, W second (z, u) ∂ρ) →
    ((p.warmTransportCrossedHeldErasedReadout cross all j hj a terminal) ∘ₘ
      Q.map (deletionRetainedRemainder terminal)) = (named second ∘ₖ projection) a := by
  intro terminal projection ξ μ hSplit hPos
  have hProj : projection a = (κ a).map (fun u ↦ (ER ((EC).symm (a, u))).1) := by
    have hRead : Measurable (Prod.fst ∘ ER ∘ (EC).symm) :=
      ((ER).measurable.comp (EC).symm.measurable).fst
    exact deletionFineHeldKernel_apply κ (Prod.fst ∘ ER ∘ (EC).symm) hRead a
  have hξ : IsProbabilityMeasure ξ := by
    change IsProbabilityMeasure (projection a)
    rw [hProj]
    exact (Measure.isProbabilityMeasure_map_iff
      (((ER).measurable.comp ((EC).symm.measurable.comp measurable_prodMk_left)).fst.aemeasurable)).mpr inferInstance
  have hRestore : μ = (ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map (ER).symm := by
    rw [← hSplit, Measure.map_map (ER).symm.measurable (ER).measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
  let J : Kernel ((st).PhysicalFreezeBranchRecord (tag).frozen) Y :=
    p.warmTransportCrossedEndpointNameKernel cross (route (endIndex second))
  let K := p.warmTransportCrossedErasedNameKernel cross (route (endIndex second))
  have hFull :
      (p.warmTransportCrossedHeldErasedReadout cross all j hj a terminal) ∘ₘ
        Q.map (deletionRetainedRemainder terminal) = J ∘ₘ μ := by
    rw [p.warmTransportCrossedHeldErasedReadout_bind cross all j hj a terminal]
    ext B hB
    have hEC : Measurable (fun u : Fin (n + 1) → X ↦ (EC).symm (a, u)) :=
      (EC).symm.measurable.comp measurable_prodMk_left
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.bind_apply hB J.aemeasurable]
    change _ = ∫⁻ z, J z B ∂Q.map (fun u ↦ (EC).symm (a, u))
    rw [lintegral_map (J.measurable_coe hB) hEC]
    rfl
  have hNamed : named second ∘ₘ ξ =
      K ∘ₘ ((ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map
        (fun q ↦ (st).warmTransportOrderedRouteErase tag markRoute hRoute (endIndex second)
          (q.1, fun i ↦ q.2 ((endIndex second).succAbove i)))) :=
    p.warmTransportCrossedCommonTiltNamed_comp cross all ordered j hj hFrozen v r reg clearance cap visitors
      fill site low ξ second hPos
  let split := (st).splitRootFreezeRecord (tag).frozen ((active) (route (endIndex second)))
  have hErase :
      (Prod.fst ∘ split) ∘ (ER).symm = fun q : Held × (Fin (m + 1) → X) ↦
        (st).warmTransportOrderedRouteErase tag markRoute hRoute (endIndex second)
          (q.1, fun i ↦ q.2 ((endIndex second).succAbove i)) :=
    funext ((st).warmTransportCommonTiltErase_eq_ordered tag markAll ordered hRoute second)
  calc
    _ = J ∘ₘ μ := hFull
    _ = K ∘ₘ μ.map (Prod.fst ∘ split) := by
      exact p.warmTransportCrossedEndpointNameKernel_comp_eq_erased cross (route (endIndex second)) μ
    _ = named second ∘ₘ ξ := by
      have hDel : Measurable (Prod.fst ∘ split) := (split).measurable.fst
      rw [hRestore, Measure.map_map hDel (ER).symm.measurable, hErase]
      exact hNamed.symm
    _ = (named second ∘ₖ projection) a := by
      ext B hB
      rw [Kernel.comp_apply' _ _ _ hB, Measure.bind_apply hB (Kernel.aemeasurable _)]

end
end BoseEinstein.WholePeriodCanonicalRawBranch

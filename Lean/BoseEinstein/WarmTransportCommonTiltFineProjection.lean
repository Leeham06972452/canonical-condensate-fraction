import BoseEinstein.WarmTransportCommonTiltNamedReadout
import BoseEinstein.WarmTransportFinePhysicalStratum

/-! The actual named warm threshold law after a coarse accepted atom is the named map of the corresponding fine physical Gibbs section. -/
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
local notation "e₀" => @deletionRouteSplitFirst X _ m
local notation "e₁" => @deletionRouteSplitLast X _ m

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
local notation "coarsen" => (st).warmTransportHeldOfSubroute tag markAll hAll markRoute hRoute
local notation "ν" => (st).warmTransportOrderedHeldMeasure tag markRoute hRoute
local notation "w" => (st).warmTransportOrderedClosedRouteWeight tag markRoute hRoute v r reg clearance cap visitors fill
local notation "closed" q => (st).warmTransportPhysicalClosedRecordLaw
  (tag).frozen v r reg clearance cap visitors fill q (tag).selection
local notation "B" sites => (st).warmTransportClosedRetainedHeldEvent tag markAll hAll r sites
local notation "named" => p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
  v r reg clearance cap visitors fill site low
local notation "projection" => (st).warmTransportFineHeldProjection tag markAll hAll markRoute hRoute
local notation "erase" => (st).warmTransportOrderedRouteErase tag markRoute hRoute

attribute [local irreducible] warmTransportCrossedErasedNameKernel
  OpenArmWholePeriodStitch.warmTransportCommonTiltMarkovReadout OpenArmWholePeriodStitch.warmTransportCommonTiltErase
  OpenArmWholePeriodStitch.warmTransportOrderedRouteErase OpenArmWholePeriodStitch.warmTransportCommonTiltWeight

/-- On any accepted atom of the retained Gibbs stratum, the coarse
named readout is the actual fine conditional and original-name map.
The atom keeps its original mass. -/
theorem warmTransportCrossedCommonTiltNamed_comp_retainedFineProjection
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (μ : Measure Coarse) [SFinite μ] (κ : Kernel Coarse (Fin (n + 1) → X)) [IsSFiniteKernel κ]
    (g : Coarse → ℝ≥0∞) (hg : Measurable g) (second : Bool) :
    let P := ((closed q) univ)⁻¹ • closed q
    let ξ := ((deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen)
    (P.restrict {z | (st).warmTransportRetainedMovingSet tag r sites z.1.1 =
      deletionOrderedRouteSupport markAll}).map EC = μ ⊗ₘ κ →
    (∀ᵐ a ∂ξ, 0 < ∫ u, W second (a, u) ∂ρ) →
    (named second ∘ₖ projection κ) ∘ₘ μ.withDensity g =
      p.warmTransportCrossedErasedNameKernel cross (route (endIndex second)) ∘ₘ
        ((ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map
          (fun a ↦ erase (endIndex second) (a.1, fun i ↦ a.2 ((endIndex second).succAbove i)))) := by
  intro P ξ hCoarse hPos
  let S := st
  let τ := tag
  let ha := hAll
  let hr := hRoute
  have hSub : deletionOrderedRouteSupport markRoute ⊆ deletionOrderedRouteSupport markAll := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨ordered a, Finset.mem_univ _, rfl⟩
  have hFine := S.warmTransportFineHeldProjection_comp_retained τ markAll ha markRoute hr
    v r reg clearance cap visitors fill hSub (Finset.disjoint_of_subset_left hSub hFrozen)
      hq hq₁ hSites μ κ g hg hCoarse
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let ξ' : Measure (S.WarmTransportOrderedHeld τ (ordered.trans markAll) hr) := ξ
  let _ : SFinite ξ' :=
    inferInstanceAs (SFinite
      (((deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen)))
  have hBind := S.warmTransportCommonTiltMarkovReadout_comp τ markAll ha hFrozen ordered hr
    v r reg clearance cap visitors fill site low ξ' second hPos
  have hErase : (S.warmTransportCommonTiltErase τ markAll ordered hr second) =
      fun a : Held × (Fin (m + 1) → X) ↦
        erase (endIndex second) (a.1, fun i ↦ a.2 ((endIndex second).succAbove i)) :=
    funext (S.warmTransportCommonTiltErase_eq_ordered τ markAll ordered hr second)
  let J := named second
  let K := projection κ
  let N := p.warmTransportCrossedErasedNameKernel cross (route (endIndex second))
  let Jphys := physical second
  let ψ : Held × (Fin (m + 1) → X) → (st).RootRemovedFreezeRecord F
      ((active) (route (endIndex second))) :=
    fun a ↦ erase (endIndex second) (a.1, fun i ↦ a.2 ((endIndex second).succAbove i))
  change (J ∘ₖ K) ∘ₘ μ.withDensity g =
    N ∘ₘ ((ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map ψ)
  calc
    _ = J ∘ₘ K ∘ₘ μ.withDensity g :=
      (Measure.comp_assoc (μ := μ.withDensity g) (κ := K) (η := J)).symm
    _ = J ∘ₘ ξ := congrArg (fun μ₀ ↦ J ∘ₘ μ₀) hFine
    _ = N ∘ₘ Jphys ∘ₘ ξ := (Measure.comp_assoc (μ := ξ) (κ := Jphys) (η := N)).symm
    _ = _ := (congrArg (fun μ₀ ↦ N ∘ₘ μ₀) hBind).trans
      (congrArg (fun μ₀ ↦ N ∘ₘ μ₀)
        (congrArg (fun φ ↦ (ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map φ) hErase))

end
end BoseEinstein.WholePeriodCanonicalRawBranch
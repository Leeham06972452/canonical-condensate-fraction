import BoseEinstein.WarmTransportCommonTiltNamedReadout
import BoseEinstein.WarmTransportCrossedOrderedCanonicalTV

/-! The two actual threshold-resampled remainders, read in the
canonical original-name convention, satisfy the local TV comparison. -/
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
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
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


attribute [local irreducible] warmTransportCrossedCommonTiltNamedReadout warmTransportCrossedErasedNameKernel
  OpenArmWholePeriodStitch.warmTransportOrderedRouteErase OpenArmWholePeriodStitch.warmTransportCommonTiltWeight

/-- The two actual threshold-resampled physical laws satisfy the signed
total-variation bound after assigning their original canonical names. -/
theorem warmTransportCrossedCommonTiltNamed_totalVariation_le
    (ξ : Measure Held) [IsProbabilityMeasure ξ]
    (h₀ : ∀ᵐ a ∂ξ, 0 < ∫ u, W false (a, u) ∂ρ)
    (h₁ : ∀ᵐ a ∂ξ, 0 < ∫ u, W true (a, u) ∂ρ)
    {δ : ℝ}
    (hClose : ∀ᵐ a ∂ξ, (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
      deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ δ) :
    let erase := (st).warmTransportOrderedRouteErase tag markRoute hRoute
    let P₀ : Measure ((st).RootRemovedFreezeRecord F ((active) (route 0))) :=
      (ξ ⊗ₘ deletionExteriorConditional ρ (W false)).map (fun q ↦ erase 0 (q.1, Fin.tail q.2))
    let P₁ : Measure ((st).RootRemovedFreezeRecord F ((active) (route (Fin.last m)))) :=
      (ξ ⊗ₘ deletionExteriorConditional ρ (W true)).map (fun q ↦ erase (Fin.last m) (q.1, Fin.init q.2))
    ∃ (hP₀ : IsFiniteMeasure P₀) (hP₁ : IsFiniteMeasure P₁),
      letI := hP₀
      letI := hP₁
      ((p.warmTransportCrossedErasedNameKernel cross (route 0) ∘ₘ P₀).toSignedMeasure -
        (p.warmTransportCrossedErasedNameKernel cross (route (Fin.last m)) ∘ₘ P₁).toSignedMeasure).totalVariation
          univ ≤ ENNReal.ofReal δ := by
  let S := st
  let τ := tag
  let ha := hAll
  let hr := hRoute
  let hMeas := S.measurable_warmTransportCommonTiltWeight τ markAll ha hFrozen ordered hr
    v r reg clearance cap visitors fill site low
  let hNonneg := S.warmTransportCommonTiltWeight_nonneg τ markAll ha hFrozen v r reg clearance cap visitors fill
    ordered hr site low
  exact p.warmTransportCrossedOrderedRoute_canonical_totalVariation_le cross route j hjR ξ (W false) (W true)
    (hMeas false) (hMeas true) (hNonneg false) (hNonneg true) h₀ h₁ hClose

end
end BoseEinstein.WholePeriodCanonicalRawBranch
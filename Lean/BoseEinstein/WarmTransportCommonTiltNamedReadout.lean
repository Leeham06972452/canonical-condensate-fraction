import BoseEinstein.WarmTransportCommonTiltReadoutMarkov
import BoseEinstein.WarmTransportCrossedCanonicalErasedKernel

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

/-- The physical warm resampling kernel followed by the actual uniform
original-name assignment at the erased seam. -/
def warmTransportCrossedCommonTiltNamedReadout (second : Bool) : Kernel Held Y :=
  p.warmTransportCrossedErasedNameKernel cross (route (endIndex second)) ∘ₖ physical second

local notation "named" => p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
  v r reg clearance cap visitors fill site low

instance isMarkovKernel_warmTransportCrossedCommonTiltNamedReadout (second : Bool) :
    IsMarkovKernel (named second) := by
  let K := p.warmTransportCrossedErasedNameKernel cross (route (endIndex second))
  let P := physical second
  have hK : IsMarkovKernel K := p.isMarkovKernel_warmTransportCrossedErasedNameKernel cross (route (endIndex second))
  have hP : IsMarkovKernel P := (st).isMarkovKernel_warmTransportCommonTiltMarkovReadout tag markAll hAll hFrozen
    ordered hRoute v r reg clearance cap visitors fill site low second
  exact @Kernel.IsMarkovKernel.comp _ _ _ _ _ _ K hK P hP

attribute [local irreducible] warmTransportCrossedErasedNameKernel
  OpenArmWholePeriodStitch.warmTransportCommonTiltMarkovReadout OpenArmWholePeriodStitch.warmTransportCommonTiltErase
  OpenArmWholePeriodStitch.warmTransportOrderedRouteErase OpenArmWholePeriodStitch.warmTransportCommonTiltWeight

/-- Exact physical joint-map law for the original-named route kernel. -/
theorem warmTransportCrossedCommonTiltNamed_comp (ξ : Measure Held) [IsProbabilityMeasure ξ]
    (second : Bool) (hPos : ∀ᵐ a ∂ξ, 0 < ∫ u, W second (a, u) ∂ρ) :
    named second ∘ₘ ξ = p.warmTransportCrossedErasedNameKernel cross (route (endIndex second)) ∘ₘ
      ((ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map
        (fun q ↦ (st).warmTransportOrderedRouteErase tag markRoute hRoute (endIndex second)
          (q.1, fun i ↦ q.2 ((endIndex second).succAbove i)))) := by
  let S := st
  let τ := tag
  let ha := hAll
  let hr := hRoute
  have hErase (second : Bool) :
      (S.warmTransportCommonTiltErase τ markAll ordered hr second) =
        fun q : Held × (Fin (m + 1) → X) ↦ S.warmTransportOrderedRouteErase τ markRoute hr (endIndex second)
          (q.1, fun i ↦ q.2 ((endIndex second).succAbove i)) :=
    funext (S.warmTransportCommonTiltErase_eq_ordered τ markAll ordered hr second)
  let K := p.warmTransportCrossedErasedNameKernel cross (route (endIndex second))
  let P := physical second
  let ξ' : Measure (S.WarmTransportOrderedHeld τ (ordered.trans markAll) hr) := ξ
  let hξ : IsProbabilityMeasure ξ' := inferInstanceAs (IsProbabilityMeasure ξ)
  let _ : SigmaFinite ξ' := IsFiniteMeasure.toSigmaFinite ξ'
  have hBind := S.warmTransportCommonTiltMarkovReadout_comp τ markAll ha hFrozen ordered hr
    v r reg clearance cap visitors fill site low ξ' second hPos
  have hB := congrArg (fun μ ↦ K ∘ₘ μ) hBind
  change (K ∘ₖ P) ∘ₘ ξ = _
  calc
    _ = K ∘ₘ P ∘ₘ ξ := (Measure.comp_assoc (μ := ξ) (κ := P) (η := K)).symm
    _ = _ := hB.trans (congrArg (fun μ ↦ K ∘ₘ μ)
      (congrArg (fun f ↦ (ξ ⊗ₘ deletionExteriorConditional ρ (W second)).map f) (hErase second)))


end
end BoseEinstein.WholePeriodCanonicalRawBranch
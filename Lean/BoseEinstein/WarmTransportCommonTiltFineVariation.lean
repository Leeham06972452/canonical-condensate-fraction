import BoseEinstein.WarmTransportCommonTiltFineProjection
import BoseEinstein.DeletionTransportKernelMixture

/-! A fine physical total-variation bound averages over the coarse accepted atom with its original mass. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere

noncomputable section

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRetained : t.root ∉ deletionOrderedRouteSupport retained)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)

instance isMarkovKernel_warmTransportFineHeldProjection
    (κ : Kernel (s.WarmTransportOrderedHeld t retained hRetained) (Fin (n + 1) → Torus b.side))
    [IsMarkovKernel κ] :
    IsMarkovKernel (s.warmTransportFineHeldProjection t retained hRetained route hRoute κ) := by
  unfold warmTransportFineHeldProjection deletionFineHeldKernel
  exact Kernel.IsMarkovKernel.map _ ((s.warmTransportOrderedClosedRoute t route hRoute).measurable.comp
    (s.warmTransportOrderedClosedRoute t retained hRetained).symm.measurable).fst

end
end BoseEinstein.OpenArmWholePeriodStitch
namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000

private theorem deletionFineProjection_mixture_totalVariation_le {E H Y : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace Y]
    (μ : Measure E) [IsFiniteMeasure μ] (K : Kernel E H) [IsMarkovKernel K]
    (J₀ J₁ : Kernel H Y) [IsMarkovKernel J₀] [IsMarkovKernel J₁]
    (ξ : Measure H) (hξ : K ∘ₘ μ = ξ) (ε : ℝ≥0∞)
    (hLocal : ∀ᵐ a ∂ξ, ((J₀ a).toSignedMeasure - (J₁ a).toSignedMeasure).totalVariation univ ≤ ε) :
    (((J₀ ∘ₖ K) ∘ₘ μ).toSignedMeasure - ((J₁ ∘ₖ K) ∘ₘ μ).toSignedMeasure).totalVariation univ ≤
      ε * μ univ := by
  subst ξ
  have hMass : (K ∘ₘ μ) univ = μ univ := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
  have hTV := deletionKernelMixture_totalVariation_le (K ∘ₘ μ) J₀ J₁ hLocal
  have h₀ : J₀ ∘ₘ K ∘ₘ μ = (J₀ ∘ₖ K) ∘ₘ μ := Measure.comp_assoc
  have h₁ : J₁ ∘ₘ K ∘ₘ μ = (J₁ ∘ₖ K) ∘ₘ μ := Measure.comp_assoc
  have hS₀ : (J₀ ∘ₘ K ∘ₘ μ).toSignedMeasure = ((J₀ ∘ₖ K) ∘ₘ μ).toSignedMeasure := by
    ext A hA
    simp only [Measure.toSignedMeasure_apply_measurable hA]
    exact congrArg (fun μ : Measure Y ↦ μ.real A) h₀
  have hS₁ : (J₁ ∘ₘ K ∘ₘ μ).toSignedMeasure = ((J₁ ∘ₖ K) ∘ₘ μ).toSignedMeasure := by
    ext A hA
    simp only [Measure.toSignedMeasure_apply_measurable hA]
    exact congrArg (fun μ : Measure Y ↦ μ.real A) h₁
  rw [hS₀, hS₁, hMass] at hTV
  exact hTV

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

/-- A fine named comparison on the actual physical stratum bounds the
coarse accepted atom by the same error times its original mass. -/
theorem warmTransportCrossedCommonTiltNamed_retainedFineProjection_totalVariation_le
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (μ : Measure Coarse) [SFinite μ] (κ : Kernel Coarse (Fin (n + 1) → X)) [IsMarkovKernel κ]
    (g : Coarse → ℝ≥0∞) (hg : Measurable g) [IsFiniteMeasure (μ.withDensity g)] (ε : ℝ≥0∞) :
    let P := ((closed q) univ)⁻¹ • closed q
    let ξ := ((deletionExteriorMeasure ν ρ (w q)).restrict (coarsen ⁻¹' (B sites))).withDensity (g ∘ coarsen)
    (P.restrict {z | (st).warmTransportRetainedMovingSet tag r sites z.1.1 =
      deletionOrderedRouteSupport markAll}).map EC = μ ⊗ₘ κ →
    (∀ᵐ a ∂ξ, ((named false a).toSignedMeasure - (named true a).toSignedMeasure).totalVariation univ ≤ ε) →
    (((named false ∘ₖ projection κ) ∘ₘ μ.withDensity g).toSignedMeasure -
      ((named true ∘ₖ projection κ) ∘ₘ μ.withDensity g).toSignedMeasure).totalVariation univ ≤
      ε * (μ.withDensity g) univ := by
  intro P ξ hCoarse hTV
  have hSub : deletionOrderedRouteSupport markRoute ⊆ deletionOrderedRouteSupport markAll := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨ordered a, Finset.mem_univ _, rfl⟩
  have hFine := (st).warmTransportFineHeldProjection_comp_retained tag markAll hAll markRoute hRoute
    v r reg clearance cap visitors fill hSub (Finset.disjoint_of_subset_left hSub hFrozen)
      hq hq₁ hSites μ κ g hg hCoarse
  exact deletionFineProjection_mixture_totalVariation_le (μ.withDensity g) (projection κ)
    (named false) (named true) ξ hFine ε hTV

end
end BoseEinstein.WholePeriodCanonicalRawBranch
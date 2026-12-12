import BoseEinstein.WarmTransportCommonTiltNamedComparison

/-! The two actual threshold-resampled remainders, read in the
canonical original-name convention, satisfy the local TV comparison. -/
namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000

private theorem warmTransport_named_finite_transfer {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsFiniteMeasure P] (h : P = Q) : IsFiniteMeasure Q := by
  subst Q
  infer_instance

private theorem warmTransport_namedTV_transfer {Y : Type*} [MeasurableSpace Y]
    (P Q P' Q' : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure P'] [IsFiniteMeasure Q'] (hP : P = P') (hQ : Q = Q') :
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ =
      (P'.toSignedMeasure - Q'.toSignedMeasure).totalVariation univ := by
  subst P' Q'
  rfl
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


local notation "named" => p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
  v r reg clearance cap visitors fill site low

attribute [local irreducible] warmTransportCrossedCommonTiltNamedReadout warmTransportCrossedErasedNameKernel
  OpenArmWholePeriodStitch.warmTransportOrderedRouteErase OpenArmWholePeriodStitch.warmTransportCommonTiltWeight

/-- The signed canonical variation estimate applies at a single fine held
record, with the actual normalized endpoint readout kernels. -/
theorem warmTransportCrossedCommonTiltNamed_apply_totalVariation_le
    (a : Held)
    (h₀ : 0 < ∫ u, W false (a, u) ∂ρ)
    (h₁ : 0 < ∫ u, W true (a, u) ∂ρ)
    {δ : ℝ} (hClose : (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
      deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ δ) :
    (((named false) a).toSignedMeasure - ((named true) a).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal δ := by
  let ξ := Measure.dirac a
  have hW (second : Bool) : Measurable (W second) :=
    (st).measurable_warmTransportCommonTiltWeight tag markAll hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill site low second
  have hPart (second : Bool) : Measurable (fun z : Held ↦ ∫ u, W second (z, u) ∂ρ) :=
    (hW second).stronglyMeasurable.integral_prod_right'.measurable
  have hDist : Measurable (fun z : Held ↦ ∫ y,
      |deletionRouteMarginalDensity ν volume e₀ (W false) (z, y) -
        deletionRouteMarginalDensity ν volume e₁ (W true) (z, y)| ∂ν) :=
    ((measurable_deletionRouteMarginalDensity ν volume e₀ (hW false)).sub
      (measurable_deletionRouteMarginalDensity ν volume e₁ (hW true))).abs.stronglyMeasurable.integral_prod_right'.measurable
  have h₀' : ∀ᵐ z ∂ξ, 0 < ∫ u, W false (z, u) ∂ρ :=
    (ae_dirac_iff (measurableSet_lt measurable_const (hPart false))).2 h₀
  have h₁' : ∀ᵐ z ∂ξ, 0 < ∫ u, W true (z, u) ∂ρ :=
    (ae_dirac_iff (measurableSet_lt measurable_const (hPart true))).2 h₁
  have hClose' : ∀ᵐ z ∂ξ, (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (z, y) -
      deletionRouteMarginalDensity ν volume e₁ (W true) (z, y)| ∂ν) ≤ δ :=
    (ae_dirac_iff (measurableSet_le hDist measurable_const)).2 hClose
  obtain ⟨_, _, hTV⟩ := p.warmTransportCrossedCommonTiltNamed_totalVariation_le
    cross all ordered j hj hFrozen v r reg clearance cap visitors fill site low ξ h₀' h₁' hClose'
  have hDirac (K : Kernel Held Y) : K ∘ₘ ξ = K a := by
    ext U hU
    rw [Measure.bind_apply hU K.aemeasurable, lintegral_dirac' a (K.measurable_coe hU)]
  have hA₀ := (hDirac (named false)).symm.trans (p.warmTransportCrossedCommonTiltNamed_comp
    cross all ordered j hj hFrozen v r reg clearance cap visitors fill site low ξ false h₀')
  have hA₁ := (hDirac (named true)).symm.trans (p.warmTransportCrossedCommonTiltNamed_comp
    cross all ordered j hj hFrozen v r reg clearance cap visitors fill site low ξ true h₁')
  simp only [Bool.false_eq_true, ite_false, Fin.succAbove_zero] at hA₀
  simp only [ite_true, Fin.succAbove_last] at hA₁
  let P₀ := ((ξ ⊗ₘ deletionExteriorConditional ρ (W false)).map
    (fun q ↦ (st).warmTransportOrderedRouteErase tag markRoute hRoute 0 (q.1, Fin.tail q.2)))
  let P₁ := ((ξ ⊗ₘ deletionExteriorConditional ρ (W true)).map
    (fun q ↦ (st).warmTransportOrderedRouteErase tag markRoute hRoute (Fin.last m) (q.1, Fin.init q.2)))
  let K₀ := p.warmTransportCrossedErasedNameKernel cross (route 0)
  let K₁ := p.warmTransportCrossedErasedNameKernel cross (route (Fin.last m))
  let Q₀ := K₀ ∘ₘ P₀
  let Q₁ := K₁ ∘ₘ P₁
  let _ : IsFiniteMeasure Q₀ := warmTransport_named_finite_transfer ((named false) a) Q₀ hA₀
  let _ : IsFiniteMeasure Q₁ := warmTransport_named_finite_transfer ((named true) a) Q₁ hA₁
  have hTV' : (Q₀.toSignedMeasure - Q₁.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal δ := hTV
  exact (warmTransport_namedTV_transfer ((named false) a) ((named true) a) Q₀ Q₁ hA₀ hA₁).trans_le hTV'
end
end BoseEinstein.WholePeriodCanonicalRawBranch






import BoseEinstein.WarmTransportHeldMarginOverlapInputs
import BoseEinstein.WarmTransportCrossedHeldGibbsVersion
import BoseEinstein.WarmTransportEndpointFlatnessScale

/-! # Transfer the physical overlap estimates to the exact crossed fibres -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open Filter GoodSiteRouting MarkedSegment MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

/-- Unary, common-edge volume, and site-count bounds on a held measure. -/
abbrev WarmTransportHeldOverlapBounds
    {b : Box} {k m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
    [Fintype s.Exterior] (fill : s.FreezeArm)
    (v : Interaction) (r u : ℝ) (cap : ℕ) (hN : 0 < N) (upper lower : ℝ)
    (all : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport all)
    (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
    (μ : Measure (s.WarmTransportOrderedHeld t all hRoot)) : Prop :=
    let X := Torus b.side
    let clearance := u ^ (1 / 16 : ℝ)
    let norm := s.warmTransportOrderedNormalizedUnary t v r u clearance cap cap fill all hRoot hFrozen
    let anchor := s.warmTransportOrderedIncomingAnchor t all hRoot hFrozen
    let labels := s.warmTransportOrderedHomeLabels t all hRoot hFrozen
    let edge := s.warmTransportCommonEdgeAllowed t all hRoot hFrozen v r u clearance cap cap fill
    ∀ᵐ a ∂μ,
      (∀ i z, norm i (a, z) ≤ upper / r ^ 3) ∧
      (∀ i j, let home i := torusRouteHome b.side hN (anchor a i)
        (periodicGrid N).Adj (home i) (home j) →
        r ^ 3 / 2 ≤ (volume : Measure X).real (edge (home i) i j (lower / r ^ 3) a)) ∧
      ∀ j : Child N, (labels (torusMeshCell b.side j) a).card ≤ cap

private theorem ae_warmTransportHeldOverlap_on_exterior
    {b : Box} {T : Temperature} {k m N : ℕ} (v : Interaction) (r u : ℝ) (cap : ℕ)
    (hN : 0 < N) {upper lower : ℝ} (hGeom : WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower)
    (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
    [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
    (hClock : s.armDuration.val = wholePeriodSegmentDuration T k / 2)
    (hHalf : s.halfTime.val = (wholePeriodCanonicalHalfTime T).val)
    (fill : s.FreezeArm) (q : ℝ) {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)
    (all : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport all)
    (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen) :
    let clearance := u ^ (1 / 16 : ℝ)
    let coord := Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure (Torus b.side)))
    let ν := s.warmTransportOrderedHeldMeasure t all hRoot
    let w := s.warmTransportOrderedClosedRouteWeight t all hRoot v r u clearance cap cap fill q
    let μ := (deletionExteriorMeasure ν coord w).restrict (s.warmTransportClosedRetainedHeldEvent t all hRoot r sites)
    WarmTransportHeldOverlapBounds s t fill v r u cap hN upper lower all hRoot hFrozen μ := by
  intro clearance coord ν w μ
  exact (hGeom hN s t hClock hHalf fill q hSites all hRoot hFrozen).mono (fun _ ha ↦ ha.2.2)

private theorem ae_warmTransportCrossedHeld_of_eq_smul {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} {scale : ℝ≥0∞} (hμ : μ = scale • ν) {P : A → Prop}
    (hP : ∀ᵐ a ∂ν, P a) : ∀ᵐ a ∂μ, P a := by
  rw [hμ]
  exact Measure.ae_smul_measure hP scale

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "reserved" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
  CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (j : WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p)

local notation "rep" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p (rep).1 (rep).2
local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p (rep).1 (rep).2 reserved
local notation "order" => @WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder b T k p j
local notation "mark" => @Function.Embedding.trans (Fin (j.val.card - 1 + 1))
  (CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (st).Active
  order (@WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p (rep).1 (rep).2)
local notation "hRoot" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem b T k
  p (rep).1 (rep).2 (j.val.card - 1) order reserved
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "hFrozen" => (@WholePeriodCanonicalRawBranch.warmTransportCrossedRouteSupport b T k
  p (rep).1 (rep).2 (j.val.card - 1) order).1
local notation "fill" => (WholePeriodCanonicalRawBranch.stitch p).canonicalFreezeFill (WholePeriodCanonicalRawBranch.tag p).root

variable (v : Interaction) (r u : ℝ) (cap : ℕ) (q : ℝ)
  {sites : Set (Torus b.side)} (hSites : MeasurableSet sites)

local notation "s₀" => u ^ (1 / 16 : ℝ)
local notation "P" => Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
local notation "ν" => (st).warmTransportOrderedHeldMeasure tag mark hRoot
local notation "w" => (st).warmTransportOrderedClosedRouteWeight tag mark hRoot v r u s₀ cap cap fill q
local notation "μ" => (deletionExteriorMeasure ν P w).restrict
  ((st).warmTransportClosedRetainedHeldEvent tag mark hRoot r sites)
local notation "Bounds" => @WarmTransportHeldOverlapBounds b k (j.val.card - 1) _
  st tag inferInstance fill v r u cap

include hSites

/-- The crossed record has the same physical times as the original. The
rounded overlap bounds therefore apply to its exact retained exterior. -/
theorem ae_warmTransportCrossedHeldOverlap_exterior {N : ℕ} (hN : 0 < N) {upper lower : ℝ}
    (hGeom : WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower) :
    Bounds hN upper lower mark hRoot hFrozen μ := by
  have hHalf : (st).halfTime.val = (wholePeriodCanonicalHalfTime T).val := rfl
  have hClock : (st).armDuration.val = wholePeriodSegmentDuration T k / 2 := by
    rw [(st).armDuration_val, hHalf]
    change (halfPieces k : ℝ) * (T.val⁻¹ / 2) = wholePeriodSegmentDuration T k / 2
    rw [wholePeriodSegmentDuration, mul_div_assoc]
  exact @ae_warmTransportHeldOverlap_on_exterior b T k (j.val.card - 1) N v r u cap
    hN upper lower hGeom st tag inferInstance inferInstance inferInstance hClock hHalf fill q sites hSites
    mark hRoot hFrozen

/-- The original raw source differs from the exterior law by a scalar,
so the overlap and home count estimates hold under the exact held law. -/
theorem ae_warmTransportCrossedHeldOverlap_fibre {N : ℕ} (hN : 0 < N) {upper lower : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1)
    (hGeom : WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower) :
    Bounds hN upper lower mark hRoot hFrozen
      (p.warmTransportCrossedHeldFibreMeasure cross v r u s₀ cap cap q sites j) := by
  exact ae_warmTransportCrossedHeld_of_eq_smul
    (p.warmTransportCrossedHeldFibreMeasure_eq_smul_exterior cross v r u s₀ cap cap hq hq₁ hSites j)
    (p.ae_warmTransportCrossedHeldOverlap_exterior cross j v r u cap q hSites hN hGeom)

end
end BoseEinstein.WholePeriodCanonicalRawBranch

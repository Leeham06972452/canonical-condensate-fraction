import BoseEinstein.WarmTransportCrossedLabelledVariation
import BoseEinstein.WarmTransportCommonTiltFineFittedAE
import BoseEinstein.WarmTransportCommonTiltNamedPointwise
import BoseEinstein.WarmTransportPhysicalRouteEdgeGeometry

/-! The weighted physical labelled atoms carry the exact fine geometric comparison. -/
namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000

variable {b : Box} {T : Temperature} {k base depth : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "s" => @WholePeriodCanonicalRawBranch.stitch b T k p
local notation "t" => @WholePeriodCanonicalRawBranch.tag b T k p
local notation "reserved" => @WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor b T k p
local notation "Index" => @WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex b T k p
local notation "X" => Torus b.side
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F (t).root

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
local notation "hFrozen" => (p.warmTransportCrossedRouteSupport (rep).1 (rep).2 all).1
local notation "fill" => (s).canonicalFreezeFill (t).root
local notation "I" => Fin (j.val.card - 1 + 1)
local notation "μ[" q "," sites "]" => p.warmTransportCrossedHeldFibreMeasure cross v r reg clearance cap visitors q sites j
local notation "κ[" hq "," hq₁ "," hSites "]" => p.warmTransportCrossedHeldGibbsKernel cross v r reg clearance cap visitors hq hq₁ hSites j

variable (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ) (α : ℝ)
  (region : Child (base ^ depth) → Set (Torus b.side)) (hα : 0 ≤ α)
local notation "Site" => Child (base ^ depth)
local notation "Path" => (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth)
local notation "Draw" => WarmRouteOutput base depth x y × (Site → I)
local notation "R" => (st).warmTransportHeldLabelledRoute (depth := depth) tag markAll hRootAll hFrozen
  v r reg clearance cap visitors quota fill hb x y α region hα
local notation "valid[" q "," labels "]" => Function.Injective (fun i : Fin ((q : Path).val.length + 1) ↦ labels ((q : Path).val.getVert i))
local notation "ord[" q "," labels "," hi "]" => (⟨fun i ↦ labels ((q : Path).val.getVert i), hi⟩ : Fin ((q : Path).val.length + 1) ↪ I)
local notation "route[" q "," labels "," hi "]" => (ord[q,labels,hi]).trans all
local notation "hRoute[" q "," labels "," hi "]" => (fun ⟨l, h⟩ ↦ hAll ⟨ord[q,labels,hi] l, h⟩ : reserved ∉ Set.range (route[q,labels,hi]))
local notation "hRootRoute[" q "," labels "," hi "]" => p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2
  (route[q,labels,hi]) reserved (hRoute[q,labels,hi])
local notation "project[" q "," labels "," hi "]" => @OpenArmWholePeriodStitch.warmTransportFineHeldProjection
  b k (j.val.card - 1) (q : Path).val.length st tag markAll hRootAll
  ((route[q,labels,hi]).trans active) (hRootRoute[q,labels,hi])
local notation "named[" q "," labels "," hi "," low "]" => p.warmTransportCrossedCommonTiltNamedReadout cross all (ord[q,labels,hi])
  reserved hAll hFrozen v r reg clearance cap visitors fill (fun i ↦ (q : Path).val.getVert i.castSucc) low

local notation "anchor" => (st).warmTransportOrderedIncomingAnchor tag markAll hRootAll hFrozen
local notation "labelsFor" => (st).warmTransportOrderedHomeLabels tag markAll hRootAll hFrozen
local notation "raw" => (st).warmTransportOrderedClosedRouteUnary tag markAll hRootAll v r reg clearance cap visitors
  fill hFrozen
local notation "norm" => (st).warmTransportOrderedNormalizedUnary tag v r reg clearance cap visitors fill markAll
  hRootAll hFrozen
local notation "terminal" => (st).warmTransportOrderedEndpointLabelWeight tag markAll hRootAll hFrozen v r reg clearance
  cap visitors fill α
local notation "event[" sites "]" => (st).warmTransportClosedRetainedHeldEvent tag markAll hRootAll r sites

/-- Fine TV on atoms that have positive weighted accepted mass. -/
def warmTransportCrossedLabelledFineTVAtWeighted
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (low : ℝ) (ε : ℝ≥0∞) (A : Set (H × Draw)) (g : H → ℝ≥0∞) : Prop :=
  ∀ (path : Path) (labels : Site → I) (hi : valid[path,labels]),
    let ξ := project[path,labels,hi] κ[hq,hq₁,hSites] ∘ₘ
      (μ[q,sites].withDensity g).withDensity (deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels))
    let N := named[path,labels,hi,low]
    let _ (second : Bool) : IsMarkovKernel (N second) :=
      p.isMarkovKernel_warmTransportCrossedCommonTiltNamedReadout cross all (ord[path,labels,hi])
        reserved hAll hFrozen v r reg clearance cap visitors fill (fun i ↦ path.val.getVert i.castSucc) low second
    ∀ᵐ e ∂ξ, ((N false e).toSignedMeasure - (N true e).toSignedMeasure).totalVariation univ ≤ ε

/-- The actual tilted readouts satisfy the fine TV estimate on the original
weighted, accepted route atoms. Terminal label positivity is needed only
on the support of the common weight. -/
theorem warmTransportCrossedLabelledFineTVAtWeighted_of_geometry
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (low : ℝ) (hLow : 0 < low) {M δ : ℝ}
    (hWidth : r = torusMeshWidth b.side (base ^ depth))
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hsSmall : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side (base ^ depth))
    (hCountSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    (hPermitted : (st).WarmTransportPermittedRouteLower markAll v r reg clearance cap visitors fill (base ^ depth) low)
    (hHomes : ∀ j : Site, torusMeshCell b.side j ⊆ sites) (hQuota : 1 < quota)
    (g : H → ℝ≥0∞) (hg : Measurable g) {A : Set (H × Draw)} (hA : MeasurableSet A)
    (hUpper : ∀ᵐ a ∂μ[q,sites], ∀ i x, norm i (a, x) ≤ M)
    (hEnd : ∀ᵐ a ∂μ[q,sites], g a ≠ 0 → ∀ j : Site, j = ancestor x depth ∨ j = ancestor y depth →
      0 < deletionLabelWeight (terminal (torusMeshCell b.side j) (region j)) a) :
    let ε := M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
    ε < 1 → (1 - ε)⁻¹ - (1 - ε) ≤ δ →
    p.warmTransportCrossedLabelledFineTVAtWeighted cross v r reg clearance cap visitors j
      hb x y quota α region hα hq hq₁ hSites low (ENNReal.ofReal δ) A g := by
  intro ε hε hδ
  let _ : IsFiniteMeasure μ[q,sites] := p.isFiniteMeasure_warmTransportCrossedHeldFibreMeasure
    cross v r reg clearance cap visitors hq hq₁ sites j
  let _ : IsMarkovKernel κ[hq,hq₁,hSites] := p.isMarkovKernel_warmTransportCrossedHeldGibbsKernel
    cross v r reg clearance cap visitors hq hq₁ hSites j
  have hN : 0 < base ^ depth := pow_pos (by omega : 0 < base) _
  have hEvent : ∀ᵐ a ∂μ[q,sites], a ∈ event[sites] := by
    rw [p.warmTransportCrossedHeldFibreMeasure_eq_smul_exterior cross v r reg clearance cap visitors hq hq₁ hSites j]
    exact Measure.ae_smul_measure (ae_restrict_mem ((st).measurableSet_warmTransportClosedRetainedHeldEvent
      tag markAll hRootAll r sites hSites)) _
  have hPart := p.ae_warmTransportCrossedHeldGibbsKernel_eq_normalized_raw cross v
    r reg clearance cap visitors hq hq₁ hSites j
  have hSelected : ∀ e : RemainingArm (tag).frozen, (tag).selection e = true → e.val.1 ∉ deletionOrderedRouteSupport markAll :=
    (p.warmTransportCrossedRouteSupport (rep).1 (rep).2 all).2
  intro path labels hi
  let m := path.val.length
  let ordered := ord[path,labels,hi]
  let sitesOnRoute := OpenArmWholePeriodStitch.warmTransportPhysicalRouteSourceSites path
  let route := ordered.trans all
  let markRoute := route.trans active
  let hRoute := hRootRoute[path,labels,hi]
  let atom := deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels)
  let Q := project[path,labels,hi] κ[hq,hq₁,hSites]
  let Ξ := (μ[q,sites].withDensity g).withDensity atom
  have hAtom : Measurable atom := measurable_deletionAcceptedRouteAtom R hA _
  have hWeight : Ξ = μ[q,sites].withDensity (g * atom) := (withDensity_mul _ hg hAtom).symm
  have hAC : (Q ∘ₘ Ξ) ≪ deletionExteriorMeasure ((st).warmTransportOrderedHeldMeasure tag markRoute hRoute)
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure X))
      ((st).warmTransportOrderedClosedRouteWeight tag markRoute hRoute v r reg clearance cap visitors fill q) := by
    rw [hWeight]
    have hExact := p.warmTransportCrossedHeldGibbsKernel_fineProjection_comp_withDensity cross v r reg clearance
      cap visitors j ordered hq hq₁ hSites (g * atom) (hg.mul hAtom)
    change Q ∘ₘ μ[q,sites].withDensity (g * atom) = _ at hExact
    rw [hExact]
    exact (withDensity_absolutelyContinuous _ _).trans
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans Measure.smul_absolutelyContinuous)
  have hCoarse : ∀ᵐ a ∂Ξ,
      a ∈ event[sites] ∧ (∀ i x, norm i (a, x) ≤ M) ∧
      (0 < ∫ u, deletionCompleteGibbsWeight (fun x y ↦ torusDistance b.side x y ≤ clearance) (raw a) u
        ∂(Measure.pi fun _ : I ↦ (volume : Measure X))) ∧
      ∀ e : Fin m, let home i := torusRouteHome b.side hN (anchor a i)
        home (ordered e.castSucc) = sitesOnRoute e ∧ (periodicGrid (base ^ depth)).Adj (home (ordered e.succ)) (sitesOnRoute e) := by
    rw [hWeight, ae_withDensity_iff (hg.mul hAtom)]
    filter_upwards [hEvent, hUpper, hPart, hEnd] with a ha hM hGibbs hEndA hNonzero
    have hgA : g a ≠ 0 := left_ne_zero_of_mul hNonzero
    have hAtomA : atom a ≠ 0 := right_ne_zero_of_mul hNonzero
    have hDraw : 0 < R a {(WarmRouteOutput.route path, labels)} := by
      change {a | (a, (WarmRouteOutput.route path, labels)) ∈ A}.indicator
        (fun a ↦ R a {(WarmRouteOutput.route path, labels)}) a ≠ 0 at hAtomA
      rw [Set.indicator_apply] at hAtomA
      split at hAtomA
      · exact pos_iff_ne_zero.mpr hAtomA
      · exact (hAtomA rfl).elim
    have hAssign := (st).warmTransportHeldLabelledRoute_assign_support tag markAll hRootAll hFrozen
      v r reg clearance cap visitors quota fill hb x y α region hα sites hHomes hQuota
      a ha path labels (hEndA hgA) hDraw
    have hHome (i : Fin (m + 1)) : torusRouteHome b.side hN (anchor a (ordered i)) = path.val.getVert i :=
      (torusRouteHome_eq_iff b.side hN (anchor a (ordered i)) (path.val.getVert i)).mpr
        (Finset.mem_filter.mp (hAssign (path.val.getVert i) (path.val.getVert_mem_support i))).2
    refine ⟨ha, hM, hGibbs.1, fun e ↦ ⟨hHome e.castSucc, ?_⟩⟩
    exact (congrArg (fun z : Site ↦ (periodicGrid (base ^ depth)).Adj z (path.val.getVert e))
      (hHome e.succ)).mpr (path.val.adj_getVert_succ e.isLt).symm
  have hEst := (st).warmTransportCommonTilt_physical_estimates_ae_fine tag markAll hRootAll hFrozen
    ordered hRoute v r reg clearance cap visitors fill sitesOnRoute low hSelected q hN hWidth hLow hPermitted
    hs hsr hsSmall hCountSmall Ξ κ[hq,hq₁,hSites] hCoarse hAC hε
  filter_upwards [hEst] with a ha
  exact p.warmTransportCrossedCommonTiltNamed_apply_totalVariation_le cross all ordered reserved hAll hFrozen
    v r reg clearance cap visitors fill sitesOnRoute low a (ha.1 false) (ha.1 true) (ha.2.trans hδ)

end
end BoseEinstein.WholePeriodCanonicalRawBranch



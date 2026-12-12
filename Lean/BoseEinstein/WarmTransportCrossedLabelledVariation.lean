import BoseEinstein.WarmTransportCrossedHeldGibbsVersion
import BoseEinstein.WarmTransportLabelledFineVariation
import BoseEinstein.DeletionTransportRouteMixtureVariation

/-! The original accepted labelled draw averages the physical fine named TV bounds. -/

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

/-- Fine named TV on the physically supported atoms of the original crossed draw. -/
def warmTransportCrossedLabelledFineTVAt
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (low : ℝ) (ε : ℝ≥0∞) (A : Set (H × Draw)) : Prop :=
  ∀ (path : Path) (labels : Site → I) (hi : valid[path,labels]),
      let ξ := project[path,labels,hi] κ[hq,hq₁,hSites] ∘ₘ
        μ[q,sites].withDensity (deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels))
      let N := named[path,labels,hi,low]
      let _ (second : Bool) : IsMarkovKernel (N second) :=
        p.isMarkovKernel_warmTransportCrossedCommonTiltNamedReadout cross all (ord[path,labels,hi])
          reserved hAll hFrozen v r reg clearance cap visitors fill (fun i ↦ path.val.getVert i.castSucc) low second
      ∀ᵐ e ∂ξ, ((N false e).toSignedMeasure - (N true e).toSignedMeasure).totalVariation univ ≤ ε

/-- The between-endpoint TV of the two actual accepted labelled readouts
is bounded by the fine error times the original, unnormalized accepted mass.
The fine hypothesis concerns only atoms that dispatch to a physical subroute. -/
theorem warmTransportCrossedLabelledAccepted_totalVariation_le
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites)
    (fallback : Kernel H Y) [IsMarkovKernel fallback] (low : ℝ) (ε : ℝ≥0∞)
    (g : H → ℝ≥0∞) (hg : Measurable g) (hgFinite : IsFiniteMeasure (μ[q,sites].withDensity g))
    {A : Set (H × Draw)} (hA : MeasurableSet A)
    (hLocal : p.warmTransportCrossedLabelledFineTVAt cross v r reg clearance cap visitors j
      hb x y quota α region hα hq hq₁ hSites low ε A) :
    let _ : IsFiniteMeasure (μ[q,sites].withDensity g) := hgFinite
    let _ : IsMarkovKernel κ[hq,hq₁,hSites] := p.isMarkovKernel_warmTransportCrossedHeldGibbsKernel
      cross v r reg clearance cap visitors hq hq₁ hSites j
    let _ : IsMarkovKernel R := (st).isMarkovKernel_warmTransportHeldLabelledRoute (depth := depth)
      tag markAll hRootAll hFrozen v r reg clearance cap visitors quota fill hb x y α region hα
    let P := (((μ[q,sites].withDensity g) ⊗ₘ R).restrict A)
    let _ : IsFiniteMeasure P := inferInstanceAs
      (IsFiniteMeasure (((μ[q,sites].withDensity g) ⊗ₘ R).restrict A))
    let L := p.warmTransportCrossedLabelledReadout cross all reserved hAll hFrozen v r reg clearance cap visitors
      fill κ[hq,hq₁,hSites] fallback low (base := base) (level := depth) (x := x) (y := y)
    let _ (second : Bool) : IsMarkovKernel (L second) :=
      p.isMarkovKernel_warmTransportCrossedLabelledReadout (base := base) (level := depth) (x := x) (y := y)
        cross all reserved hAll hFrozen v r reg clearance cap visitors fill κ[hq,hq₁,hSites] fallback low second
    ((L false ∘ₘ P).toSignedMeasure - (L true ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ := by
  intro hFinite hMarkov hR P hP L hL
  apply p.warmTransportCrossedLabelledAccepted_totalVariation_of_fine cross all reserved hAll hFrozen
    v r reg clearance cap visitors fill hb x y quota α region hα (μ[q,sites].withDensity g) κ[hq,hq₁,hSites]
    fallback low ε hA
  intro path labels hi
  let atom := deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels)
  have hAtom : Measurable atom := measurable_deletionAcceptedRouteAtom R hA _
  let Q := project[path,labels,hi] κ[hq,hq₁,hSites]
  have hProd : (μ[q,sites].withDensity g).withDensity atom =
      (μ[q,sites].withDensity atom).withDensity g := by
    rw [← withDensity_mul _ hg hAtom, ← withDensity_mul _ hAtom hg, mul_comm]
  have hAbs : (Q ∘ₘ (μ[q,sites].withDensity g).withDensity atom) ≪
      (Q ∘ₘ μ[q,sites].withDensity atom) := by
    rw [hProd]
    exact (withDensity_absolutelyContinuous _ _).comp_right Q
  exact hAbs.ae_le (hLocal path labels hi)

end
end BoseEinstein.WholePeriodCanonicalRawBranch





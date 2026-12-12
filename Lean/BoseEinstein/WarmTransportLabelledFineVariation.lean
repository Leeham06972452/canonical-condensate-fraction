import BoseEinstein.WarmTransportCrossedLabelledReadout
import BoseEinstein.DeletionTransportRouteMixtureVariation

/-! The original accepted labelled draw averages the physical fine named TV bounds. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000

private theorem warmTransport_comp_totalVariation_le {E H Y : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace Y]
    (μ : Measure E) [IsFiniteMeasure μ] (K : Kernel E H) [IsMarkovKernel K]
    (L₀ L₁ : Kernel H Y) [IsMarkovKernel L₀] [IsMarkovKernel L₁]
    (ε : ℝ≥0∞)
    (hLocal : ∀ᵐ a ∂(K ∘ₘ μ), ((L₀ a).toSignedMeasure - (L₁ a).toSignedMeasure).totalVariation univ ≤ ε) :
    (((L₀ ∘ₖ K) ∘ₘ μ).toSignedMeasure - ((L₁ ∘ₖ K) ∘ₘ μ).toSignedMeasure).totalVariation univ ≤
      ε * μ univ := by
  have hMass : (K ∘ₘ μ) univ = μ univ := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
  have hTV := deletionKernelMixture_totalVariation_le (K ∘ₘ μ) L₀ L₁ hLocal
  have hSigned (L : Kernel H Y) [IsMarkovKernel L] :
      (L ∘ₘ K ∘ₘ μ).toSignedMeasure = ((L ∘ₖ K) ∘ₘ μ).toSignedMeasure := by
    ext S hS
    simp only [Measure.toSignedMeasure_apply_measurable hS]
    exact congrArg (fun M : Measure Y ↦ M.real S) Measure.comp_assoc
  rw [hSigned L₀, hSigned L₁, hMass] at hTV
  exact hTV

variable {b : Box} {T : Temperature} {k n base depth : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => @WholePeriodCanonicalRawBranch.recorded b T k p
local notation "orig" => WholePeriodCanonicalRawBranch.stitch p
local notation "origTag" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k orig origTag
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k orig origTag
local notation "Y" => (orig).RootRemovedFreezeRecord F root

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (all : Fin (n + 1) ↪ CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1)
  (j : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (hj : j ∉ Set.range all)

local notation "rep" => @WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative b T k p cross
local notation "st" => @WholePeriodCanonicalRawBranch.crossedStitch b T k p (rep).1 (rep).2
local notation "active" => @WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark b T k p (rep).1 (rep).2
local notation "tag" => @WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag b T k p (rep).1 (rep).2 j
local notation "markAll" => all.trans (active)
local notation "hRootAll" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p (rep).1 (rep).2 all j hj
local notation "H" => (st).WarmTransportOrderedHeld tag markAll hRootAll
local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)

variable (hFrozen : Disjoint (deletionOrderedRouteSupport (all.trans
      (p.warmTransportCrossedFreeMark (p.warmTransportCrossedOrbitRepresentative cross).1
        (p.warmTransportCrossedOrbitRepresentative cross).2)))
    (p.warmTransportCrossedAuxiliaryTag (p.warmTransportCrossedOrbitRepresentative cross).1
      (p.warmTransportCrossedOrbitRepresentative cross).2 j).frozen)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : (WholePeriodCanonicalRawBranch.crossedStitch p
    (p.warmTransportCrossedOrbitRepresentative cross).1 (p.warmTransportCrossedOrbitRepresentative cross).2).FreezeArm)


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
local notation "hRoute[" q "," labels "," hi "]" => (fun ⟨l, h⟩ ↦ hj ⟨ord[q,labels,hi] l, h⟩ : j ∉ Set.range (route[q,labels,hi]))
local notation "hRootRoute[" q "," labels "," hi "]" => p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2
  (route[q,labels,hi]) j (hRoute[q,labels,hi])
local notation "project[" q "," labels "," hi "]" => @OpenArmWholePeriodStitch.warmTransportFineHeldProjection
  b k n (q : Path).val.length st tag markAll hRootAll
  ((route[q,labels,hi]).trans active) (hRootRoute[q,labels,hi])
local notation "named[" q "," labels "," hi "," low "]" => p.warmTransportCrossedCommonTiltNamedReadout cross all (ord[q,labels,hi])
  j hj hFrozen v r reg clearance cap visitors fill (fun i ↦ (q : Path).val.getVert i.castSucc) low

/-- The between-endpoint TV of the two actual accepted labelled readouts
is bounded by the fine error times the original, unnormalized accepted mass.
The fine hypothesis concerns only atoms that dispatch to a physical subroute. -/
theorem warmTransportCrossedLabelledAccepted_totalVariation_of_fine
    (μ : Measure H) [IsFiniteMeasure μ] (κ : Kernel H (I → X)) [IsMarkovKernel κ]
    (fallback : Kernel H Y) [IsMarkovKernel fallback] (low : ℝ) (ε : ℝ≥0∞)
    {A : Set (H × Draw)} (hA : MeasurableSet A)
    (hLocal : ∀ (path : Path) (labels : Site → I) (hi : valid[path,labels]),
      let ξ := project[path,labels,hi] κ ∘ₘ
        μ.withDensity (deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels))
      ∀ᵐ e ∂ξ, (((named[path,labels,hi,low] false) e).toSignedMeasure -
        ((named[path,labels,hi,low] true) e).toSignedMeasure).totalVariation univ ≤ ε) :
    let P := ((μ ⊗ₘ R).restrict A)
    let L := p.warmTransportCrossedLabelledReadout cross all j hj hFrozen v r reg clearance cap visitors
      fill κ fallback low (base := base) (level := depth) (x := x) (y := y)
    ((L false ∘ₘ P).toSignedMeasure - (L true ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ := by
  intro P L
  let K (second : Bool) := p.warmTransportCrossedLabelledAtomKernel cross all j hj hFrozen
    v r reg clearance cap visitors fill κ fallback low second
    (base := base) (level := depth) (x := x) (y := y)
  let _ (second : Bool) (d : Draw) : IsMarkovKernel (K second d) :=
    p.isMarkovKernel_warmTransportCrossedLabelledAtomKernel cross all j hj hFrozen
      v r reg clearance cap visitors fill κ fallback low second d
  change ((deletionRouteKernel (K false) ∘ₘ P).toSignedMeasure -
    (deletionRouteKernel (K true) ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ
  apply deletionRouteKernel_comp_accepted_totalVariation_le_of_uniformAtomVariation μ R hA
  rintro ⟨_ | path, labels⟩
  · simp only [K, warmTransportCrossedLabelledAtomKernel, sub_self, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_zero]
    exact bot_le
  · by_cases hi : valid[path,labels]
    · let ξ := μ.withDensity (deletionAcceptedRouteAtom R A (WarmRouteOutput.route path, labels))
      let Q := project[path,labels,hi] κ
      have hAtom (second : Bool) : K second (WarmRouteOutput.route path, labels) =
          named[path,labels,hi,low] second ∘ₖ Q := by
        unfold K warmTransportCrossedLabelledAtomKernel
        dsimp only
        rw [dite_eq_left hi]
      have hTV := warmTransport_comp_totalVariation_le ξ Q (named[path,labels,hi,low] false)
        (named[path,labels,hi,low] true) ε (hLocal path labels hi)
      have hSigned (second : Bool) :
          (K second (WarmRouteOutput.route path, labels) ∘ₘ ξ).toSignedMeasure =
            ((named[path,labels,hi,low] second ∘ₖ Q) ∘ₘ ξ).toSignedMeasure := by
        ext S hS
        simp only [Measure.toSignedMeasure_apply_measurable hS]
        exact congrArg (fun J : Kernel H Y ↦ (J ∘ₘ ξ).real S) (hAtom second)
      change ((K false (WarmRouteOutput.route path, labels) ∘ₘ ξ).toSignedMeasure -
        (K true (WarmRouteOutput.route path, labels) ∘ₘ ξ).toSignedMeasure).totalVariation univ ≤ ε * ξ univ
      rw [hSigned false, hSigned true]
      exact hTV
    · have hFallback (second : Bool) : K second (WarmRouteOutput.route path, labels) = fallback := by
        unfold K warmTransportCrossedLabelledAtomKernel
        dsimp only
        rw [dite_eq_right hi]
      simp only [hFallback false, hFallback true, sub_self, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.variation_zero]
      exact bot_le

end
end BoseEinstein.WholePeriodCanonicalRawBranch













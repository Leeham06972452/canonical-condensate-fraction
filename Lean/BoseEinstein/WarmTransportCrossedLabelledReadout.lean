import BoseEinstein.WarmTransportCrossedAcceptedAtomReadout
import BoseEinstein.WarmTransportCommonTiltFineVariation
import BoseEinstein.DeletionTransportRouteAtoms
import BoseEinstein.WarmTransportAcceptedAtomChart
import BoseEinstein.WarmTransportFiniteRouteAtoms
import BoseEinstein.WarmTransportPhysicalHingeReadout

/-! Measurable dispatch to the physical named kernel for each labelled route. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open GoodSiteRouting MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {T : Temperature} {k n base level : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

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
local notation "hAll" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p (rep).1 (rep).2 all j hj
local notation "Held" => (st).WarmTransportOrderedHeld tag markAll hAll
local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)

variable (hFrozen : Disjoint (deletionOrderedRouteSupport (all.trans
      (p.warmTransportCrossedFreeMark (p.warmTransportCrossedOrbitRepresentative cross).1
        (p.warmTransportCrossedOrbitRepresentative cross).2)))
    (p.warmTransportCrossedAuxiliaryTag (p.warmTransportCrossedOrbitRepresentative cross).1
      (p.warmTransportCrossedOrbitRepresentative cross).2 j).frozen)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : (WholePeriodCanonicalRawBranch.crossedStitch p
    (p.warmTransportCrossedOrbitRepresentative cross).1 (p.warmTransportCrossedOrbitRepresentative cross).2).FreezeArm)
  {x y : ℕ → Child base}

local notation "Draw" => WarmRouteOutput base level x y × (Child (base ^ level) → I)

include p cross all j hj hFrozen v r reg clearance cap visitors fill

/-- The local named route readout is chosen entirely by the emitted path
and its label assignment. The fallback is used on rejected paths and
assignments that repeat a label along the route. -/
def warmTransportCrossedLabelledAtomKernel
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ) (second : Bool) (d : Draw) : Kernel Held Y :=
  match d.1 with
  | .rejected => fallback
  | .route q =>
    let names : Fin (q.val.length + 1) → I := fun i ↦ d.2 (q.val.getVert i)
    if hi : Function.Injective names then
      let ordered : Fin (q.val.length + 1) ↪ I := ⟨names, hi⟩
      let route := ordered.trans all
      let hRoute : j ∉ Set.range route := fun ⟨i, h⟩ ↦ hj ⟨ordered i, h⟩
      let hMark := p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2 route j hRoute
      let read := p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
        v r reg clearance cap visitors fill (fun i ↦ q.val.getVert i.castSucc) low second
      read ∘ₖ (st).warmTransportFineHeldProjection tag markAll hAll (route.trans active) hMark κ
    else fallback

instance isMarkovKernel_warmTransportCrossedLabelledAtomKernel
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ) [IsMarkovKernel κ] [IsMarkovKernel fallback]
    (second : Bool) (d : Draw) :
    IsMarkovKernel (p.warmTransportCrossedLabelledAtomKernel cross all j hj hFrozen v r reg clearance cap visitors
      fill κ fallback low second d) := by
  unfold warmTransportCrossedLabelledAtomKernel
  split
  · infer_instance
  · dsimp only
    split
    · infer_instance
    · infer_instance

/-- The route-specific kernels assemble into a measurable physical readout
of the original accepted labelled sampler. -/
def warmTransportCrossedLabelledReadout
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ) (second : Bool) : Kernel (Held × Draw) Y :=
  deletionRouteKernel (p.warmTransportCrossedLabelledAtomKernel cross all j hj hFrozen v r reg clearance cap
    visitors fill κ fallback low second)

instance isMarkovKernel_warmTransportCrossedLabelledReadout
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ) [IsMarkovKernel κ] [IsMarkovKernel fallback]
    (second : Bool) :
    IsMarkovKernel (p.warmTransportCrossedLabelledReadout (base := base) (level := level) (x := x) (y := y)
      cross all j hj hFrozen v r reg clearance cap visitors fill
      κ fallback low second) := by
  unfold warmTransportCrossedLabelledReadout
  infer_instance

/-- On a physically valid atom, dispatch selects exactly the canonical
threshold kernel indexed by the accepted path's ordered labels. -/
theorem warmTransportCrossedLabelledReadout_apply_valid
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ)
    {Good : (l : ℕ) → Child (base ^ l) → Prop} (q : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (home : I → Child (base ^ level))
    (hs : ∀ i ∈ q.val.val.support.toFinset, home (labels i) = i) (second : Bool) (a : Held) :
    let ordered := deletionAcceptedOrderedLabels q labels home hs
    let route := ordered.trans all
    let hRoute : j ∉ Set.range route := fun ⟨i, h⟩ ↦ hj ⟨ordered i, h⟩
    let hMark := p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2 route j hRoute
    p.warmTransportCrossedLabelledReadout cross all j hj hFrozen v r reg clearance cap visitors fill
        κ fallback low second (a, WarmRouteOutput.route q.val, labels) =
      ((p.warmTransportCrossedCommonTiltNamedReadout cross all ordered j hj hFrozen
          v r reg clearance cap visitors fill (fun i ↦ deletionAcceptedOrderedSites q i.castSucc) low second) ∘ₖ
        (st).warmTransportFineHeldProjection tag markAll hAll (route.trans active) hMark κ) a := by
  intro ordered route hRoute hMark
  change p.warmTransportCrossedLabelledAtomKernel cross all j hj hFrozen v r reg clearance cap visitors fill
        κ fallback low second (WarmRouteOutput.route q.val, labels) a = _
  unfold warmTransportCrossedLabelledAtomKernel
  have hInj : Function.Injective (fun i : Fin (q.val.val.length + 1) ↦ labels (q.val.val.getVert i)) := ordered.injective
  dsimp only
  rw [dite_eq_left hInj]
  rfl

/-- The actual finite-dispatched named readout of a valid atom is the
erased canonical readout of its full physical threshold-tilted Gibbs law. -/
theorem warmTransportCrossedLabelledReadout_apply_eq_likelihood
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ) [IsMarkovKernel κ]
    {Good : (l : ℕ) → Child (base ^ l) → Prop} (q : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (home : I → Child (base ^ level))
    (hs : ∀ i ∈ q.val.val.support.toFinset, home (labels i) = i) (second : Bool) (a : Held)
    {M η : ℝ} (hLow : 0 < low) (hm : 0 < base ^ level)
    (hWidth : r = torusMeshWidth b.side (base ^ level)) (hTargetUpper : 2 / r ^ 3 ≤ M)
    (hs₀ : 0 ≤ clearance) (hsr : clearance ≤ r) :
    let u := (st).warmTransportOrderedNormalizedUnary tag v r reg clearance cap visitors fill markAll hAll hFrozen
    let raw := (st).warmTransportOrderedClosedRouteUnary tag markAll hAll v r reg clearance cap visitors fill hFrozen a
    let ρ := Measure.pi (fun _ : I ↦ (volume : Measure X))
    let bad := fun x y ↦ torusDistance b.side x y ≤ clearance
    let π := ρ.withDensity (fun x ↦ ENNReal.ofReal
      (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad raw) x))
    let initial := labels (if second then ancestor y level else ancestor x level)
    let R := (st).warmTransportCommonAcceptedLikelihood tag markAll hAll hFrozen v r reg clearance cap
      visitors fill a q labels home second initial low
    let Q := π.withDensity (fun x ↦ ENNReal.ofReal (R x))
    (∀ i, ∀ᵐ z ∂(volume : Measure X), u i (a, z) ≤ M) →
    (0 < ∫ x, deletionCompleteGibbsWeight bad raw x ∂ρ) →
    (∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real
        ((st).warmTransportCommonEdgeAllowed tag markAll hAll hFrozen v r reg clearance cap visitors fill
          (home i) i j low a)) →
    (0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) →
    M * (4 * Real.pi * clearance ^ 3) / (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η →
    η < 1 →
    κ a = π →
    p.warmTransportCrossedLabelledReadout cross all j hj hFrozen v r reg clearance cap visitors fill
        κ fallback low second (a, WarmRouteOutput.route q.val, labels) =
      (p.warmTransportCrossedHeldErasedReadout cross all j hj a initial) ∘ₘ Q.map (deletionRetainedRemainder initial) := by
  intro u raw ρ bad π initial R Q hM hPart hVolume hSmall hη hη₁ hκ
  let ordered := deletionAcceptedOrderedLabels q labels home hs
  let route := ordered.trans all
  have hRoute : j ∉ Set.range route := fun ⟨i, h⟩ ↦ hj ⟨ordered i, h⟩
  let hMark := p.warmTransportCrossedAuxiliaryTag_notMem (rep).1 (rep).2 route j hRoute
  have hValid : deletionValidSiteLabels q.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels := ⟨rfl, hs⟩
  have hTerminal : ordered (if second then Fin.last q.val.val.length else 0) = initial := by
    cases second
    · change labels (q.val.val.getVert 0) = labels (ancestor x level)
      rw [q.val.val.getVert_zero]
    · change labels (q.val.val.getVert q.val.val.length) = labels (ancestor y level)
      rw [q.val.val.getVert_length]
  have hChart := (st).warmTransportCommonAcceptedLikelihood_physicalAtomChart
    tag markAll hAll hFrozen v r reg clearance cap visitors fill a q labels home second initial hLow hm hWidth
    hTargetUpper hs₀ hsr hM hPart hValid hVolume hSmall hη hη₁ hMark
  let EC := (st).warmTransportOrderedClosedRoute tag markAll hAll
  let ER := (st).warmTransportOrderedClosedRoute tag (route.trans active) hMark
  let projection := (st).warmTransportFineHeldProjection tag markAll hAll (route.trans active) hMark κ
  have hProj : projection a = π.map (fun x ↦ (ER (EC.symm (a, x))).1) := by
    have hRead : Measurable (Prod.fst ∘ ER ∘ EC.symm) := (ER.measurable.comp EC.symm.measurable).fst
    change deletionFineHeldKernel κ (Prod.fst ∘ ER ∘ EC.symm) a = _
    rw [deletionFineHeldKernel_apply κ _ hRead a, hκ]
    rfl
  have hEq := p.warmTransportCrossedAcceptedAtomReadout_eq_likelihood cross all ordered j hj
    hFrozen v r reg clearance cap visitors fill (fun i ↦ deletionAcceptedOrderedSites q i.castSucc) low a κ Q second
  change _ =
    (p.warmTransportCrossedHeldErasedReadout cross all j hj a initial) ∘ₘ Q.map (deletionRetainedRemainder initial)
  rw [p.warmTransportCrossedLabelledReadout_apply_valid cross all j hj hFrozen v r reg clearance cap visitors fill
    κ fallback low q labels home hs second a, ← hTerminal]
  symm
  apply hEq
  · change (Q.map (fun x ↦ EC.symm (a, x))).map ER = projection a ⊗ₘ _
    rw [hProj]
    exact hChart.1
  · change ∀ᵐ z ∂projection a, _
    rw [hProj]
    exact hChart.2

set_option maxHeartbeats 2100000 in
/-- The actual accepted physical labelled readout, with its canonical
Markov naming and route resampling, is the normalized fixed-hinge
likelihood mixture on a crossed held Gibbs fibre. -/
theorem warmTransportCrossedLabelledAcceptedReadout_signed_eq_fixedHinge
    (κ : Kernel Held (I → X)) (fallback : Kernel Held Y) (low : ℝ)
    [IsMarkovKernel κ] [IsMarkovKernel fallback]
    (hb : 4 ≤ base) (quota : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (region : Child (base ^ level) → Set X) (a : Held) (second : Bool)
    {M η : ℝ} (hLow : 0 < low) (hWidth : r = torusMeshWidth b.side (base ^ level))
    (hTargetUpper : 2 / r ^ 3 ≤ M) (hs₀ : 0 ≤ clearance) (hsr : clearance ≤ r) :
    let leaf := (st).warmTransportHeldPhysicalLeaf tag markAll hAll r quota (base := base) (depth := level) a
    let Good := recursivelyGood level (routePatternLeaf (routeLeafPattern leaf level))
    let O := routeObstacle Good
    let hChild : ∀ l < level, ∀ (w : Child (base ^ l)) (z : Child base),
        Good l w → Safe (O l w) z → Good (l + 1) (nextPoint base l (w, z)) :=
      fun l _ ↦ routeObstacle_safe_child (recursivelyGood_near (routePatternLeaf (routeLeafPattern leaf level))) l
    let first := if second then ancestor y level else ancestor x level
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) level)
      ((st).warmTransportOrderedIncomingAnchor tag markAll hAll hFrozen a i)
    let site := (st).warmTransportOrderedSitePMF (base := base) (depth := level) tag markAll hAll hFrozen
      v r reg clearance cap visitors fill α (torusMeshCell b.side) region (measurableSet_torusMeshCell b.side)
      (ancestor x level) (ancestor y level) hα a
    let norm := (st).warmTransportOrderedNormalizedUnary tag v r reg clearance cap visitors fill markAll hAll hFrozen
    let raw := (st).warmTransportOrderedClosedRouteUnary tag markAll hAll v r reg clearance cap visitors fill hFrozen a
    let ρ := Measure.pi (fun _ : I ↦ (volume : Measure X))
    let bad := fun x y ↦ torusDistance b.side x y ≤ clearance
    let π := ρ.withDensity (fun x ↦ ENNReal.ofReal
      (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad raw) x))
    let R := (st).warmTransportHeldLabelledRoute (depth := level) tag markAll hAll hFrozen v r reg clearance cap visitors
      quota fill hb x y α region hα
    let L := p.warmTransportCrossedLabelledReadout cross all j hj hFrozen v r reg clearance cap visitors
      fill κ fallback low second
    let A := {z : Held × Draw | z.2.1 ≠ WarmRouteOutput.rejected}
    let hA : MeasurableSet A :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton (WarmRouteOutput.rejected :
        WarmRouteOutput base level x y)).compl
    let C := warmTransportAcceptedReadout R A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout R A hA L
    (hAccept : Accepted level Good O x y) →
    (∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M) →
    (0 < ∫ x, deletionCompleteGibbsWeight bad raw x ∂ρ) →
    (∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real
        ((st).warmTransportCommonEdgeAllowed tag markAll hAll hFrozen v r reg clearance cap visitors fill
          (home i) i j low a)) →
    (0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) →
    M * (4 * Real.pi * clearance ^ 3) / (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η →
    η < 1 →
    κ a = π →
    let P := GoodRoutePath Good x y level
    let Atom := P × (Child (base ^ level) → I)
    let mass := acceptedRouteMass hb hAccept hChild level
    (∀ (q : P) (l : Child (base ^ level) → I),
      0 < mass q * deletionLabelAssignmentMass (fun u ↦ (site u).toMeasure) l →
      ∀ i ∈ q.val.val.support.toFinset, home (l i) = i) →
    let fibreLikelihood (i : I) (q : P) (l : Child (base ^ level) → I) :=
      (st).warmTransportCommonAcceptedLikelihood tag markAll hAll hFrozen v r reg clearance cap visitors fill
        a q l home second i low
    let w₀ (i : I) (d : Atom) := mass d.1 *
      deletionLabelAssignmentMass (fun u ↦ (deletionConditionedSitePMF site first i u).toMeasure) d.2
    let RR (i : I) := averagedDeletionLikelihood Finset.univ (w₀ i) (fun d ↦ fibreLikelihood i d.1 d.2)
    let Q (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal (RR i u))
    let K := p.warmTransportCrossedHeldErasedReadout cross all j hj a
    (hQ : ∀ i, IsFiniteMeasure (Q i)) →
    let _ (i : I) : IsFiniteMeasure (Q i) := hQ i
    (C a).toSignedMeasure =
      ∑ i, (site first).toMeasure.real {i} •
        (K i ∘ₘ (Q i).map (deletionRetainedRemainder i)).toSignedMeasure := by
  intro leaf Good O hChild first home site norm raw ρ bad π R L A hA C hC
    hAccept hM hPart hVolume hSmall hη hη₁ hκ P Atom mass hSupport fibreLikelihood w₀ RR Q K hQ hQ'
  have hm : 0 < base ^ level := pow_pos (by omega) _
  exact (st).warmTransportHeldLabelledReadout_signed_eq_fixedHingeLikelihood tag markAll hAll hFrozen v r reg clearance
    cap visitors quota fill hb x y α region hα a hAccept second L K hLow hWidth hTargetUpper hs₀ hsr
    hM hPart hSmall hη hη₁ hVolume
    (fun q l h ↦ p.warmTransportCrossedLabelledReadout_apply_eq_likelihood cross all j hj hFrozen
      v r reg clearance cap visitors fill κ fallback low q l home (hSupport q l h) second a
      hLow hm hWidth hTargetUpper hs₀ hsr hM hPart hVolume hSmall hη hη₁ hκ) hQ

end
end BoseEinstein.WholePeriodCanonicalRawBranch

import BoseEinstein.WarmTransportHeldLabelledRestriction
import BoseEinstein.WarmTransportAcceptedHingeReadout
import BoseEinstein.WarmTransportCommonAcceptedProbability

/-! Pointwise equality for named readouts of the actual warm labelled route. -/
/-! # Support of the accepted physical labelled draw -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (marks : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport marks)
  (hFrozen : Disjoint (deletionOrderedRouteSupport marks) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors quota : ℕ) (fill : s.FreezeArm)
  (hb : 4 ≤ base) (x y : ℕ → Child base) (α : ℝ) (region : Child (base ^ depth) → Set (Torus b.side))

local notation "Held" => s.WarmTransportOrderedHeld t marks hRoot
local notation "leaf" => @warmTransportHeldPhysicalLeaf b k n s t marks hRoot r quota base depth
local notation "good" a => recursivelyGood depth (routePatternLeaf (routeLeafPattern (leaf a) depth))
local notation "child" a => fun (j : ℕ) (_ : j < depth) ↦ routeObstacle_safe_child
  (recursivelyGood_near (depth := depth) (routePatternLeaf (routeLeafPattern (leaf a) depth))) j
local notation "R" => s.warmTransportHeldPhysicalKernel t marks hRoot r quota (depth := depth) hb x y
local notation "Out" => WarmRouteOutput base depth x y
local notation "Labels" => Child (base ^ depth) → Fin (n + 1)
local notation "draw" => s.warmTransportHeldLabelledRoute (depth := depth) t marks hRoot hFrozen
  v r reg clearance cap visitors quota fill hb x y α region

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "A" => {z : Held × (Out × Labels) | z.2.1 ≠ WarmRouteOutput.rejected}
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill marks hRoot hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t marks hRoot v r reg clearance cap visitors fill hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t marks hRoot hFrozen
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "domain" => s.warmTransportCommonEdgeAllowed t marks hRoot hFrozen v r reg clearance cap visitors fill
local notation "likelihood" =>
  s.warmTransportCommonAcceptedLikelihood t marks hRoot hFrozen v r reg clearance cap visitors fill

/-- On an accepted physical held fibre, the actual measured labelled
readout is the mixture of the normalized full-section tilts conditioned
on their deleted hinges. Each positive atom uses its local physical
readout, with the same canonical naming. -/
theorem warmTransportHeldLabelledReadout_signed_eq_fixedHingeLikelihood
    {Y : Type*} [MeasurableSpace Y]
    (hα : 0 ≤ α) (a : Held) (hAccept : Accepted depth (good a) (routeObstacle (good a)) x y)
    (second : Bool) (L : Kernel (Held × (Out × Labels)) Y) [IsMarkovKernel L]
    (K : (i : I) → Kernel ({l : I // l ≠ i} → X) Y) [∀ i, IsMarkovKernel (K i)]
    {low M η : ℝ} (hLow : 0 < low) (hWidth : r = torusMeshWidth b.side (base ^ depth))
    (hTargetUpper : 2 / r ^ 3 ≤ M) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))
    (hη : M * (4 * Real.pi * clearance ^ 3) /
      (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η) (hη₁ : η < 1) :
    let P := GoodRoutePath (good a) x y depth
    let first := if second then ancestor y depth else ancestor x depth
    let siteDraw := s.warmTransportOrderedSitePMF (base := base) (depth := depth) t marks hRoot hFrozen
      v r reg clearance cap visitors fill α (torusMeshCell b.side) region (measurableSet_torusMeshCell b.side)
      (ancestor x depth) (ancestor y depth) hα a
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) depth) (anchor a i)
    let φ := @deletionRetainedRemainder I X
    let emit := s.warmTransportHeldLabelledRouteEmit t marks hRoot r quota x y a
    let mass := acceptedRouteMass hb hAccept (child a) depth
    let π := (ρ).withDensity
      (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad (raw a)) u))
    let F := fun (i : I) (p : P) (l : Labels) ↦ likelihood a p l home second i low
    let single (i : I) (p : P) (l : Labels) := π.withDensity (fun u ↦ ENNReal.ofReal (F i p l u))
    let w₀ (i : I) (d : P × Labels) := mass d.1 * deletionLabelAssignmentMass
      (fun j ↦ ((deletionConditionedSitePMF siteDraw first i) j).toMeasure) d.2
    let RR (i : I) := averagedDeletionLikelihood Finset.univ (w₀ i) (fun d ↦ F i d.1 d.2)
    let Q (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal (RR i u))
    let C := warmTransportAcceptedReadout (draw hα) A L
    let _ : IsMarkovKernel C := isMarkovKernel_warmTransportAcceptedReadout (draw hα) A
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton (WarmRouteOutput.rejected : Out)).compl) L
    (∀ i j, (periodicGrid (base ^ depth)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) →
    (∀ p l, 0 < mass p * deletionLabelAssignmentMass (fun j ↦ (siteDraw j).toMeasure) l →
      L (a, emit (p, l)) = K (l first) ∘ₘ (single (l first) p l).map (φ (l first))) →
    (hQ : ∀ i, IsFiniteMeasure (Q i)) →
    let _ (i : I) : IsFiniteMeasure (Q i) := hQ i
    (C a).toSignedMeasure =
      ∑ i, (siteDraw first).toMeasure.real {i} • (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure := by
  intro P first siteDraw home φ emit mass π F single w₀ RR Q C hC hVolume hAtom hQ hQ'
  have hm : 0 < base ^ depth := pow_pos (by omega) _
  have hInt (i : I) (p : P) (l : Labels) : Integrable (F i p l) π :=
    (s.warmTransportCommonAcceptedLikelihood_integrable_mean_one t marks hRoot hFrozen v r reg clearance
      cap visitors fill a p l home second i hLow hm hWidth hTargetUpper hs₀ hs hM hPart hVolume
      hSmall hη hη₁).1
  have hProps (i : I) (p : P) (l : Labels) : Measurable (F i p l) ∧ ∀ u, 0 ≤ F i p l u :=
    s.warmTransportCommonAcceptedLikelihood_properties t marks hRoot hFrozen v r reg clearance cap visitors
      fill a p l home second i low
  have hAS : MeasurableSet (A : Set (Held × (Out × Labels))) :=
    (measurableSet_singleton (WarmRouteOutput.rejected : Out)).compl.preimage (measurable_fst.comp measurable_snd)
  exact warmTransportAcceptedReadout_signed_eq_fixedHingeLikelihood hb hAccept (child a)
    (draw hα) hAS L a emit
    (s.warmTransportHeldLabelledRoute_restrict_eq_range t marks hRoot hFrozen v r reg clearance cap visitors quota
      fill hb x y α region hα a hAccept)
    (s.warmTransportHeldLabelledRoute_accepted_mass t marks hRoot hFrozen v r reg clearance cap visitors quota
      fill hb x y α region hα a hAccept)
    siteDraw first π φ measurable_deletionRetainedRemainder K F (fun i p l ↦ (hProps i p l).1)
    (fun i p l ↦ (hProps i p l).2) hInt
    (fun p l ↦ s.warmTransportHeldLabelledRoute_emit_atom t marks hRoot hFrozen v r reg clearance
      cap visitors quota fill hb x y α region hα a hAccept p l) hAtom

/-- Multiplying the fixed-hinge PMF mixture by the actual unary terminal
intensity restores the per-label unary weights in the margin bound. -/
theorem warmTransportHeldLabelledReadout_terminalIntensity_smul
    {Y : Type*} [MeasurableSpace Y] (hα : 0 ≤ α) (a : Held)
    (j : Child (base ^ depth)) (hj : j = ancestor x depth ∨ j = ancestor y depth)
    (hDenom : 0 < α * (volume : Measure X).real (region j))
    (hPos : 0 < deletionLabelWeight (s.warmTransportOrderedEndpointLabelWeight t marks hRoot hFrozen
      v r reg clearance cap visitors fill α (torusMeshCell b.side j) (region j)) a)
    (T : I → SignedMeasure Y) :
    let labels := s.warmTransportOrderedHomeLabels t marks hRoot hFrozen (torusMeshCell b.side j) a
    let q (i : I) := ∫ z in region j, norm i (a, z)
    let d := α * (volume : Measure X).real (region j)
    let P := s.warmTransportOrderedSitePMF (base := base) (depth := depth) t marks hRoot hFrozen
      v r reg clearance cap visitors fill α (torusMeshCell b.side) region (measurableSet_torusMeshCell b.side)
      (ancestor x depth) (ancestor y depth) hα a
    deletionLabelWeight (s.warmTransportOrderedEndpointLabelWeight t marks hRoot hFrozen
      v r reg clearance cap visitors fill α (torusMeshCell b.side j) (region j)) a •
        (∑ i, (P j).toMeasure.real {i} • T i) = d⁻¹ • ∑ i ∈ labels, q i • T i := by
  intro labels q d P
  rw [s.deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t marks hRoot hFrozen v r reg clearance
    cap visitors fill, deletionEndpointIntensity]
  change ((∑ i ∈ labels, q i) / d) • (∑ i, (P j).toMeasure.real {i} • T i) = _
  rw [div_eq_inv_mul, ← smul_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  have hTerm (i : I) : (∑ l ∈ labels, q l) * (P j).toMeasure.real {i} =
      if i ∈ labels then q i else 0 :=
    s.warmTransportOrderedSitePMF_terminal_mul_mass t marks hRoot hFrozen v r reg clearance cap visitors fill a
      α hα (torusMeshCell b.side) region (measurableSet_torusMeshCell b.side)
      (ancestor x depth) (ancestor y depth) j hj hDenom hPos i
  simp_rw [hTerm, ite_smul, zero_smul, ← Finset.sum_filter]
  congr 1
  ext i
  simp

end
end BoseEinstein.OpenArmWholePeriodStitch

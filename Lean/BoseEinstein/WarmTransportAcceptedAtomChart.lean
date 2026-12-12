import BoseEinstein.WarmTransportAcceptedRoutePhysicalReadout
import BoseEinstein.WarmTransportAcceptedConditionalProbability

/-! The exact chart law for an accepted physical threshold atom. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1900000
attribute [local irreducible] warmTransportOrderedNormalizedUnary torusDistance

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "domain" => s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
local notation "targets" => s.warmTransportCommonAcceptedTarget t all hAll hFrozen v r reg clearance cap visitors fill
local notation "tilt" => s.warmTransportCommonAcceptedTilt t all hAll hFrozen v r reg clearance cap visitors fill
local notation "likelihood" =>
  s.warmTransportCommonAcceptedLikelihood t all hAll hFrozen v r reg clearance cap visitors fill

variable {base level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop} {x y : ℕ → Child base}

/-- The probability law of a valid physical threshold atom, after
reconstructing the closed record and reexposing only its selected route,
has the fine Gibbs exterior and the local threshold conditional.
The fine tilted partition is positive almost everywhere on that exterior. -/
theorem warmTransportCommonAcceptedLikelihood_physicalAtomChart
    (a : Held) (p : GoodRoutePath Good x y level) (labels : Child (base ^ level) → I)
    (home : I → Child (base ^ level)) (second : Bool) (initial : I) {low M η : ℝ}
    (hLow : 0 < low) (hm : 0 < base ^ level) (hWidth : r = torusMeshWidth b.side (base ^ level))
    (hTargetUpper : 2 / r ^ 3 ≤ M) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels)
    (hVolume : ∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a))
    (hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))
    (hη : M * (4 * Real.pi * clearance ^ 3) /
      (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η) (hη₁ : η < 1) :
    let o := deletionAcceptedOrderedLabels p labels home hValid.2
    let rt := o.trans all
    let μR := Measure.pi (fun _ : Fin (p.val.val.length + 1) ↦ (volume : Measure X))
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := likelihood a p labels home second initial low
    let Q := π.withDensity (fun u ↦ ENNReal.ofReal (R u))
    ∀ (hRt : t.root ∉ deletionOrderedRouteSupport rt),
      let EA := s.warmTransportOrderedClosedRoute t all hAll
      let ER := s.warmTransportOrderedClosedRoute t rt hRt
      let edge (e : Fin p.val.val.length) := deletionAcceptedOrderedSites p e.castSucc
      let W := s.warmTransportCommonTiltWeight t all hAll hFrozen o hRt v r reg clearance cap visitors fill
        edge low second
      let ξ := π.map (fun u ↦ (ER ((EA).symm (a, u))).1)
      (Q.map (fun u ↦ (EA).symm (a, u))).map ER =
        ξ ⊗ₘ deletionExteriorConditional μR W ∧
      ∀ᵐ e ∂ξ, 0 < ∫ u, W (e, u) ∂μR := by
  intro o rt μR π R Q hRt EA ER edge W ξ
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ 2 / r ^ 3).trans hTargetUpper
  obtain ⟨hLaw, hProb, hf, _, _, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr.le hM hPart
  have hπ : IsProbabilityMeasure π := by dsimp only [π]; rw [hLaw]; exact hProb
  let f := fun i u ↦ norm i (a, u)
  let F := deletionCompleteGibbsWeight bad f
  let S := deletionOrderedRouteSupport o
  let μC := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X))
  let μS := Measure.pi (fun _ : S ↦ (volume : Measure X))
  let splitS := splitConfinedGroups (fun _ : I ↦ X) S
  let ext := deletionExteriorMeasure μC μS (F ∘ splitS.symm)
  have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  obtain ⟨hF, hFI, hF₀⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad f
    (fun i ↦ hf.measurable i ()) (fun i ↦ hf.integrable i ()) (fun i ↦ hf.nonneg i ())
  have hπEq : π = (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F u)) := hLaw
  have hExt : π.map (Prod.fst ∘ deletionOrderedRouteSplit o X) = ext := by
    rw [hπEq]
    exact deletionExteriorMeasure_eq_map_orderedRoute_fst (ordered := o) hF hF₀ hFI
  obtain ⟨hg, hDom⟩ :=
    s.warmTransportCommonAcceptedTilt_bounds_of_edgeVolume t all hAll hFrozen v r reg clearance cap visitors fill
      a p labels home second initial hLow hm hWidth hTargetUpper hM hPart hValid hVolume
  have hChart : (Q.map (fun u ↦ (EA).symm (a, u))).map ER = ξ ⊗ₘ deletionExteriorConditional μR W := by
    apply s.warmTransportOrderedSubroute_map_resampling t all hAll o hRt a π Q (deletionExteriorConditional μR W)
    rw [hExt]
    exact s.warmTransportCommonAcceptedLikelihood_map_orderedRoute t all hAll hFrozen v r reg clearance cap visitors
      fill a p labels home second initial hLow hM₀ hs₀ hs hM hPart hValid hSmall hη hη₁ hg hDom hRt
  refine ⟨hChart, ?_⟩
  obtain ⟨hInt, hMean⟩ :=
    s.warmTransportCommonAcceptedLikelihood_integrable_mean_one t all hAll hFrozen v r reg clearance cap visitors
      fill a p labels home second initial hLow hm hWidth hTargetUpper hs₀ hs hM hPart hVolume hSmall hη hη₁
  have hR₀ (u : I → X) : 0 ≤ R u :=
    (s.warmTransportCommonAcceptedLikelihood_properties t all hAll hFrozen v r reg clearance cap visitors fill
      a p labels home second initial low).2 u
  have hQ : IsProbabilityMeasure Q := ⟨by
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hR₀), hMean, ENNReal.ofReal_one]⟩
  have hEA : Measurable (fun u : I → X ↦ (EA).symm (a, u)) :=
    (EA).symm.measurable.comp measurable_prodMk_left
  have hξ : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff (((ER).measurable.comp hEA).fst.aemeasurable)).mpr hπ
  have hFin : IsProbabilityMeasure ((Q.map (fun u ↦ (EA).symm (a, u))).map ER) := by
    exact (Measure.isProbabilityMeasure_map_iff (ER).measurable.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff hEA.aemeasurable).mpr hQ)
  have hMass : IsProbabilityMeasure (ξ ⊗ₘ deletionExteriorConditional μR W) := hChart ▸ hFin
  exact deletionExteriorConditional_ae_partition_pos_of_probability ξ μR
    (s.measurable_warmTransportCommonTiltWeight t all hAll hFrozen o hRt v r reg clearance cap visitors fill
      edge low second)
    (s.warmTransportCommonTiltWeight_nonneg t all hAll hFrozen v r reg clearance cap visitors fill
      o hRt edge low second) hMass

end
end BoseEinstein.OpenArmWholePeriodStitch

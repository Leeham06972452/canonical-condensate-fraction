import BoseEinstein.WarmTransportCommonAcceptedMargin
import BoseEinstein.DeletionTransportActualRouteComparison

/-! The accepted likelihood is the measured local threshold resampling law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private deletionCompleteGibbsWeight_reindex from BoseEinstein.DeletionTransportOrderedRouteSection
open private measurable_deletionRetainedPositionWeight from BoseEinstein.DeletionTransportRetainedConditional

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000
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

/-- After exposing the unselected positions, the full accepted likelihood
keeps their exact Gibbs marginal and resamples the chosen route using its
physical threshold weight. -/
theorem warmTransportCommonAcceptedLikelihood_map_orderedRoute
    (a : Held) (p : GoodRoutePath Good x y level) (labels : Child (base ^ level) → I)
    (home : I → Child (base ^ level)) (second : Bool) (initial : I) {low M η domination : ℝ}
    (hLow : 0 < low) (hM₀ : 0 ≤ M) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels)
    (hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))
    (hη : M * (4 * Real.pi * clearance ^ 3) /
      (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η) (hη₁ : η < 1) :
    let f := fun i z ↦ norm i (a, z)
    let g := tilt a p labels home second initial low
    let ordered := deletionAcceptedOrderedLabels p labels home hValid.2
    let route := ordered.trans all
    let S := deletionOrderedRouteSupport ordered
    let split := deletionOrderedRouteSplit ordered X
    let μC := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X))
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure X))
    let μR := Measure.pi (fun _ : Fin (p.val.val.length + 1) ↦ (volume : Measure X))
    let F := deletionCompleteGibbsWeight bad f
    let ext := deletionExteriorMeasure μC μS (F ∘ (splitConfinedGroups (fun _ : I ↦ X) S).symm)
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := likelihood a p labels home second initial low
    DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i) →
    (∀ i z, g i z ≤ domination * f i z) →
    ∀ (hRoute : t.root ∉ deletionOrderedRouteSupport route),
      let EA := s.warmTransportOrderedClosedRoute t all hAll
      let ER := s.warmTransportOrderedClosedRoute t route hRoute
      let held := fun out ↦ (ER ((EA).symm (a, split.symm (out, fun _ ↦ 0)))).1
      let edge (e : Fin p.val.val.length) := deletionAcceptedOrderedSites p e.castSucc
      let W := s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
        edge low second
      (π.withDensity (fun u ↦ ENNReal.ofReal (R u))).map split =
        ext ⊗ₘ (deletionExteriorConditional μR W).comap held
          (((ER).measurable.comp ((EA).symm.measurable.comp
            (measurable_const.prodMk (split.symm.measurable.comp (measurable_id.prodMk measurable_const))))).fst) := by
  intro f g ordered route S split μC μS μR F ext π R hg hDom hRoute EA ER held edge W
  obtain ⟨hLaw, _, hf, hSupp, hCap, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a
      (hs₀.trans hs) hM hPart
  have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  obtain ⟨hF, hFI, hF₀⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad f
    (fun i ↦ hf.measurable i ()) (fun i ↦ hf.integrable i ()) (fun i ↦ hf.nonneg i ())
  obtain ⟨hG, _, _⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad g
    (fun i ↦ hg.measurable i ()) (fun i ↦ hg.integrable i ()) (fun i ↦ hg.nonneg i ())
  have hOutside (i : I) (hi : i ∉ S) : g i = f i := by
    have h₁ := deletionRouteChange1_eq_base_of_notMem ordered f (targets a p labels low) hi
    have h₂ := deletionRouteChange2_eq_base_of_notMem ordered f (targets a p labels low) hi
    unfold g warmTransportCommonAcceptedTilt
    rw [dite_eq_left hValid]
    unfold deletionAcceptedEdgeTilt
    cases second
    · exact h₁
    · exact h₂
  have hgSupp (i : I) (z : X) (hz : g i z ≠ 0) : torusDistance b.side (anchor a i) z ≤ 6 * r := by
    apply hSupp i z
    intro hz₀
    change f i z = 0 at hz₀
    have hd := hDom i z
    rw [hz₀, mul_zero] at hd
    exact hz (le_antisymm hd (hg.nonneg i () z))
  let splitS := splitConfinedGroups (fun _ : I ↦ X) S
  let G := deletionCompleteGibbsWeight bad g
  have hPos : ∀ᵐ y ∂ext, 0 < ∫ u, G (splitS.symm (y, u)) ∂μS :=
    (deletionTorusTiltSection_pos_ae b.side S (anchor a) f g hs₀ hs (fun i ↦ hf.nonneg i ()) hF hSupp
      hg hgSupp hOutside hM₀ hCap hSmall hη hη₁).mono fun _ h ↦ h.2
  have hAbsolute : ∀ᵐ y ∂ext, ∀ᵐ u ∂μS, F (splitS.symm (y, u)) = 0 → G (splitS.symm (y, u)) = 0 :=
    Eventually.of_forall fun y ↦ Eventually.of_forall fun u ↦
      deletionCompleteGibbsWeight_zero_of_dominated bad f g _ (fun i ↦ hg.nonneg i ()) hDom (splitS.symm (y, u))
  let coord := deletionOrderedRouteCoordinates ordered X
  let weight (p : ({i // i ∉ S} → X) × (Fin (p.val.val.length + 1) → X)) :=
    deletionCompleteGibbsWeight bad (fun i ↦ (deletionRetainedPositionMask S bad p.1).indicator (g (ordered i))) p.2
  have hWeight : Measurable weight := by
    have hEq (q : ({i // i ∉ S} → X) × (Fin (p.val.val.length + 1) → X)) :
        weight q = deletionRetainedPositionWeight S bad g (q.1, coord.symm q.2) := by
      change _ = deletionCompleteGibbsWeight bad (deletionRetainedPositionUnary S bad g q.1) (coord.symm q.2)
      rw [deletionCompleteGibbsWeight_reindex (deletionOrderedRouteLabels ordered)]
      have hArray : (coord.symm q.2) ∘ deletionOrderedRouteLabels ordered = q.2 := by
        funext i
        exact (deletionOrderedRouteCoordinates_apply ordered (coord.symm q.2) i).symm.trans
          (congrFun (coord.apply_symm_apply q.2) i)
      rw [hArray]
      rfl
    rw [show weight = _ from funext hEq]
    exact (measurable_deletionRetainedPositionWeight S bad hBad g (fun i ↦ hg.measurable i ())).comp
      (measurable_fst.prodMk (coord.symm.measurable.comp measurable_snd))
  have hRead : R = deletionSectionLikelihood (fun _ : I ↦ volume) S F G := by
    have hS : S = p.val.val.support.toFinset.image labels :=
      deletionAcceptedOrderedLabels_range p labels home hValid.2
    change (if deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels then
        deletionSectionLikelihood (fun _ : I ↦ volume) (p.val.val.support.toFinset.image labels) F G
      else fun _ ↦ 1) = deletionSectionLikelihood (fun _ : I ↦ volume) S F G
    rw [ite_eq_left hValid, hS]
  have hπ : π = (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F u)) := hLaw
  rw [hπ, hRead, deletionSectionLikelihood_map_orderedRoute volume ordered bad f g hF hG hF₀ hFI
    hWeight hPos hAbsolute]
  have hSFinite : SFinite ext := by unfold ext deletionExteriorMeasure; infer_instance
  apply Measure.compProd_congr
  filter_upwards [hPos] with out hOut
  change 0 < ∫ u, G (splitS.symm (out, u)) ∂μS at hOut
  let c := deletionCompleteGibbsWeight bad (fun i : {j // j ∉ S} ↦ f i) out
  have hFactor (u : Fin (p.val.val.length + 1) → X) :
      G (split.symm (out, u)) = c * W (held out, u) :=
    s.warmTransportCommonAcceptedTilt_split_eq_physical t all hAll hFrozen v r reg clearance cap visitors fill
      a p labels home second initial hLow hValid hRoute out (fun _ ↦ 0) u
  have hOutsideEq : (fun i : {j // j ∉ S} ↦ g i) = (fun i : {j // j ∉ S} ↦ f i) :=
    funext fun i ↦ hOutside i i.property
  have hWeightEq (u : Fin (p.val.val.length + 1) → X) :
      G (split.symm (out, u)) = c * weight (out, u) := by
    change deletionCompleteGibbsWeight bad g ((deletionOrderedRouteSplit ordered X).symm (out, u)) = _
    rw [deletionCompleteGibbsWeight_orderedRouteSplit ordered bad g out u, hOutsideEq]
  have hc : c ≠ 0 := by
    intro hc₀
    have hZero (u : S → X) : G (splitS.symm (out, u)) = 0 := by
      have h := hFactor (coord u)
      change G (splitS.symm (out, coord.symm (coord u))) = c * W (held out, coord u) at h
      simpa only [MeasurableEquiv.symm_apply_apply, hc₀, zero_mul] using h
    exact hOut.ne' (by simp [hZero])
  have hWeightRead : (fun u ↦ weight (out, u)) = fun u ↦ W (held out, u) :=
    funext fun u ↦ mul_left_cancel₀ hc ((hWeightEq u).symm.trans (hFactor u))
  rw [Kernel.comap_apply, deletionExteriorConditional_apply μR hWeight,
    deletionExteriorConditional_apply μR
      (s.measurable_warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill
        edge low second), hWeightRead]

/-- A half-cell threshold region for each directed edge supplies the
normalization, physical upper bound, and domination needed for the exact
accepted resampling law. -/
theorem warmTransportCommonAcceptedTilt_bounds_of_edgeVolume
    (a : Held) (p : GoodRoutePath Good x y level) (labels : Child (base ^ level) → I)
    (home : I → Child (base ^ level)) (second : Bool) (initial : I) {low M : ℝ}
    (hLow : 0 < low) (hm : 0 < base ^ level) (hWidth : r = torusMeshWidth b.side (base ^ level))
    (hTargetUpper : 2 / r ^ 3 ≤ M)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hValid : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels)
    (hVolume : ∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) :
    let f := fun i z ↦ norm i (a, z)
    let g := tilt a p labels home second initial low
    let C := max 1 (2 / (r ^ 3 * low))
    DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i) ∧
      ∀ i z, g i z ≤ C * f i z := by
  intro f g C
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  obtain ⟨_, _, hf, _, _, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr.le hM hPart
  have hEdge (e : Fin p.val.val.length) :
      Measurable (targets a p labels low e) ∧ (∫ z, targets a p labels low e z) = 1 ∧
      (∀ z, 0 ≤ targets a p labels low e z ∧ targets a p labels low e z ≤ M) ∧
      ∀ z, targets a p labels low e z ≤ C * f (labels (deletionAcceptedOrderedSites p e.castSucc)) z ∧
        targets a p labels low e z ≤ C * f (labels (deletionAcceptedOrderedSites p e.succ)) z := by
    let source := deletionAcceptedOrderedSites p e.castSucc
    let i := labels source
    let j := labels (deletionAcceptedOrderedSites p e.succ)
    let A := domain source i j low a
    have hSource : home i = source := hValid.2 _ (deletionAcceptedOrderedSites_mem p _)
    have hAdj : (periodicGrid (base ^ level)).Adj (home i) (home j) :=
      deletionAcceptedOrderedLabels_adj p labels home hValid.2 e
    have hVol : r ^ 3 / 2 ≤ (volume : Measure X).real A := by
      dsimp only [A]
      rw [← hSource]
      exact hVolume i j hAdj
    have hAMeas : MeasurableSet A := measurable_prodMk_left
      (s.measurableSet_warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill source i j low)
    have hTMeas : Measurable (targets a p labels low e) :=
      (s.measurable_warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
        source i j low).comp measurable_prodMk_left
    obtain ⟨_, hTOne, hT₀, hTBound⟩ := s.warmTransportCommonEdgeTarget_domination t all hAll hFrozen
      v r reg clearance cap visitors fill source i j low a hm hLow (hWidth ▸ hVol)
    have hTUpper (z : X) : targets a p labels low e z ≤ M := by
      change A.indicator (fun _ ↦ (1 : ℝ)) z / (∫ u, A.indicator (fun _ ↦ (1 : ℝ)) u) ≤ M
      rw [integral_indicator_const _ hAMeas, smul_eq_mul, mul_one]
      have hAPos := (show 0 < r ^ 3 / 2 by positivity).trans_le hVol
      calc
        _ ≤ 1 / (volume : Measure X).real A :=
          div_le_div_of_nonneg_right (indicator_le_self' (fun _ _ ↦ zero_le_one) z) hAPos.le
        _ ≤ 1 / (r ^ 3 / 2) := one_div_le_one_div_of_le (by positivity) hVol
        _ = 2 / r ^ 3 := by field_simp
        _ ≤ M := hTargetUpper
    have hRatio : 2 / (torusMeshWidth b.side (base ^ level) ^ 3 * low) ≤ C := by
      rw [← hWidth]
      exact le_max_right _ _
    exact ⟨hTMeas, hTOne, fun z ↦ ⟨hT₀ z, hTUpper z⟩, fun z ↦
      ⟨(hTBound z).1.trans (mul_le_mul_of_nonneg_right hRatio (hf.nonneg i () z)),
        (hTBound z).2.trans (mul_le_mul_of_nonneg_right hRatio (hf.nonneg j () z))⟩⟩
  have ht : DeletionGibbsUnaryBounds volume M (fun e (_ : Unit) ↦ targets a p labels low e) :=
    ⟨fun e _ ↦ (hEdge e).1, fun e _ ↦ (hEdge e).2.1, fun e _ u ↦ ((hEdge e).2.2.1 u).1,
      fun e _ ↦ Eventually.of_forall fun u ↦ ((hEdge e).2.2.1 u).2⟩
  have hTilt := deletionAcceptedEdgeTilt_properties volume p labels home second initial hValid f
    (targets a p labels low) (le_max_left 1 _) hf ht (fun e ↦ (hEdge e).2.2.2)
  have hTiltEq : g = deletionAcceptedEdgeTilt p labels home second initial hValid f (targets a p labels low) :=
    dite_eq_left hValid
  rw [hTiltEq]
  exact ⟨hTilt.1, hTilt.2.2.2⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

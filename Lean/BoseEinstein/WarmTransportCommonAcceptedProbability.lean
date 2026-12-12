import BoseEinstein.WarmTransportCommonAcceptedSection

/-! The accepted threshold-resampled warm mixture is a probability law. -/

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

/-- The physical single-draw likelihood has mean one under the exact held
Gibbs probability. Positivity of the changed partition follows from the
normalized edge targets and the actual hard-exclusion cap. -/
theorem warmTransportCommonAcceptedLikelihood_integrable_mean_one
    (a : Held) (p : GoodRoutePath Good x y level) (labels : Child (base ^ level) → I)
    (home : I → Child (base ^ level)) (second : Bool) (initial : I) {low M η : ℝ}
    (hLow : 0 < low) (hm : 0 < base ^ level) (hWidth : r = torusMeshWidth b.side (base ^ level))
    (hTargetUpper : 2 / r ^ 3 ≤ M) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hVolume : ∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a))
    (hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))
    (hη : M * (4 * Real.pi * clearance ^ 3) /
      (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η) (hη₁ : η < 1) :
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := likelihood a p labels home second initial low
    Integrable R π ∧ (∫ u, R u ∂π) = 1 := by
  intro π R
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ 2 / r ^ 3).trans hTargetUpper
  obtain ⟨hLaw, hProb, hf, hSupp, hCap, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr.le hM hPart
  have hπ : IsProbabilityMeasure π := by
    dsimp only [π]
    rw [hLaw]
    exact hProb
  by_cases hValid : deletionValidSiteLabels p.val.val.support.toFinset
    (if second then ancestor y level else ancestor x level) initial home labels
  · let S := p.val.val.support.toFinset.image labels
    let f := fun i z ↦ norm i (a, z)
    let g := tilt a p labels home second initial low
    let F := deletionCompleteGibbsWeight bad f
    let G := deletionCompleteGibbsWeight bad g
    let μC := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X))
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure X))
    let split := splitConfinedGroups (fun _ : I ↦ X) S
    let ext := deletionExteriorMeasure μC μS (F ∘ split.symm)
    obtain ⟨hg, hDom⟩ :=
      s.warmTransportCommonAcceptedTilt_bounds_of_edgeVolume t all hAll hFrozen v r reg clearance cap visitors fill
        a p labels home second initial hLow hm hWidth hTargetUpper hM hPart hValid hVolume
    have hOutside (i : I) (hi : i ∉ S) : g i = f i := by
      let ordered := deletionAcceptedOrderedLabels p labels home hValid.2
      have hS : deletionOrderedRouteSupport ordered = S :=
        deletionAcceptedOrderedLabels_range p labels home hValid.2
      have hi' : i ∉ deletionOrderedRouteSupport ordered := hS ▸ hi
      unfold g warmTransportCommonAcceptedTilt
      rw [dite_eq_left hValid]
      unfold deletionAcceptedEdgeTilt
      cases second
      · exact deletionRouteChange1_eq_base_of_notMem ordered f (targets a p labels low) hi'
      · exact deletionRouteChange2_eq_base_of_notMem ordered f (targets a p labels low) hi'
    have hBad : MeasurableSet {z : X × X | bad z.1 z.2} :=
      measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
    obtain ⟨hF, hFI, hF₀⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad f
      (fun i ↦ hf.measurable i ()) (fun i ↦ hf.integrable i ()) (fun i ↦ hf.nonneg i ())
    obtain ⟨hG, _, hG₀⟩ := deletionCompleteGibbsWeight_properties (μ := volume) bad hBad g
      (fun i ↦ hg.measurable i ()) (fun i ↦ hg.integrable i ()) (fun i ↦ hg.nonneg i ())
    have hgSupp (i : I) (z : X) (hz : g i z ≠ 0) : torusDistance b.side (anchor a i) z ≤ 6 * r := by
      apply hSupp i z
      intro hz₀
      change f i z = 0 at hz₀
      have h := hDom i z
      change g i z ≤ max 1 (2 / (r ^ 3 * low)) * f i z at h
      rw [hz₀, mul_zero] at h
      exact hz (le_antisymm h (hg.nonneg i () z))
    have hPos : ∀ᵐ y ∂ext, 0 < ∫ u, G (split.symm (y, u)) ∂μS :=
      (deletionTorusTiltSection_pos_ae b.side S (anchor a) f g hs₀ hs (fun i ↦ hf.nonneg i ()) hF hSupp
        hg hgSupp hOutside hM₀ hCap hSmall hη hη₁).mono fun _ h ↦ h.2
    have hAbsolute : ∀ᵐ y ∂ext, ∀ᵐ u ∂μS, F (split.symm (y, u)) = 0 → G (split.symm (y, u)) = 0 :=
      Eventually.of_forall fun y ↦ Eventually.of_forall fun u ↦
        deletionCompleteGibbsWeight_zero_of_dominated bad f g _ (fun i ↦ hg.nonneg i ()) hDom (split.symm (y, u))
    have hR : R = deletionSectionLikelihood (fun _ : I ↦ volume) S F G := ite_eq_left hValid
    have hπEq : π = (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F u)) := hLaw
    rw [hπEq, hR]
    exact deletionSectionLikelihood_integrable_mean_one volume S hF hG hF₀ hG₀ hFI hProb hPos hAbsolute
  · have hR : R = (fun _ ↦ 1) := ite_eq_right hValid
    rw [hR]
    exact ⟨integrable_const _, by simp⟩

/-- Averaging the physical resamplings over the actual accepted route and
any fixed-hinge site draw preserves probability. Consequently the unary
weighting in the held margin is also the total mass of the changed law. -/
theorem isProbabilityMeasure_warmTransportCommonAcceptedLikelihoodMixture
    {depth : ℕ} {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)}
    (hb : 4 ≤ base) (hLevel : level ≤ depth) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (w : Child (base ^ j)) (u : Child base), Good j w → Safe (O j w) u →
      Good (j + 1) (nextPoint base j (w, u)))
    (a : Held) (home : I → Child (base ^ level)) (second : Bool) (initial : I)
    (draw : Child (base ^ level) → PMF I) {low M η : ℝ}
    (hLow : 0 < low) (hWidth : r = torusMeshWidth b.side (base ^ level))
    (hTargetUpper : 2 / r ^ 3 ≤ M) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    (hM : ∀ i, ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hVolume : ∀ i j, (periodicGrid (base ^ level)).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a))
    (hSmall : 0 < 1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)))
    (hη : M * (4 * Real.pi * clearance ^ 3) /
      (1 - M * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))) ≤ η) (hη₁ : η < 1) :
    let P := GoodRoutePath Good x y level
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := fun p : P ↦ deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure)
      (fun labels ↦ likelihood a p labels home second initial low)
    let mix := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild level) R
    IsProbabilityMeasure (π.withDensity (fun u ↦ ENNReal.ofReal (mix u))) := by
  intro P π R mix
  have hm : 0 < base ^ level := pow_pos (by omega) _
  have hSingle (p : P) (labels : Child (base ^ level) → I) :
      Integrable (likelihood a p labels home second initial low) π ∧
      (∫ u, likelihood a p labels home second initial low u ∂π) = 1 :=
    s.warmTransportCommonAcceptedLikelihood_integrable_mean_one t all hAll hFrozen v r reg clearance cap visitors fill
      a p labels home second initial hLow hm hWidth hTargetUpper hs₀ hs hM hPart hVolume hSmall hη hη₁
  have hInt (p : P) : Integrable (R p) π :=
    integrable_deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure)
      (fun labels ↦ likelihood a p labels home second initial low) (fun labels ↦ (hSingle p labels).1)
  have hMean (p : P) : (∫ u, R p u ∂π) = 1 :=
    integral_deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure)
      (fun labels ↦ likelihood a p labels home second initial low)
      (fun labels ↦ (hSingle p labels).1) (fun labels ↦ (hSingle p labels).2)
  have hMixInt : Integrable mix π :=
    integrable_finsetSum _ (fun p _ ↦ (hInt p).const_mul _)
  have hMixMean : (∫ u, mix u ∂π) = 1 :=
    averagedDeletionLikelihood_mean_one _ _ R (sum_acceptedRouteMass hb hAccept hChild level hLevel)
      (fun p _ ↦ hInt p) (fun p _ ↦ hMean p)
  have hMix₀ (u : I → X) : 0 ≤ mix u := by
    unfold mix averagedDeletionLikelihood
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (acceptedRouteMass_nonneg hb hAccept hChild level p)
      (Finset.sum_nonneg fun labels _ ↦ mul_nonneg (deletionLabelAssignmentMass_nonneg _ _)
        ((s.warmTransportCommonAcceptedLikelihood_properties t all hAll hFrozen v r reg clearance cap visitors fill
          a p labels home second initial low).2 u))
  exact ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hMixInt (Eventually.of_forall hMix₀), hMixMean, ENNReal.ofReal_one]⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.WarmTransportCommonRouteLikelihoodReadout
import BoseEinstein.WarmTransportConditionedSitePMF
import BoseEinstein.WarmTransportHeldHitVariation

/-! The terminal margin of the actual warm conditional resampling. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000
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

variable {base level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop} {x y : ℕ → Child base}

/-- The likelihood of a single accepted threshold resampling with a fixed
hinged label. Assignments incompatible with the prescribed label carry no
weight under its conditioned site draw. -/
def warmTransportCommonAcceptedLikelihood (a : Held) (p : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (home : I → Child (base ^ level))
    (second : Bool) (initial : I) (low : ℝ) : (I → X) → ℝ :=
  let sites := p.val.val.support.toFinset
  let first := if second then ancestor y level else ancestor x level
  let f := fun i u ↦ norm i (a, u)
  if deletionValidSiteLabels sites first initial home labels then
    deletionSectionLikelihood (fun _ : I ↦ volume) (sites.image labels)
      (deletionCompleteGibbsWeight bad f)
      (deletionCompleteGibbsWeight bad (tilt a p labels home second initial low))
  else fun _ ↦ 1

local notation "likelihood" =>
  s.warmTransportCommonAcceptedLikelihood t all hAll hFrozen v r reg clearance cap visitors fill

theorem warmTransportCommonAcceptedLikelihood_properties (a : Held) (p : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (home : I → Child (base ^ level))
    (second : Bool) (initial : I) (low : ℝ) :
    Measurable (likelihood a p labels home second initial low) ∧
      ∀ u, 0 ≤ likelihood a p labels home second initial low u := by
  let f := fun i u ↦ norm i (a, u)
  let g := tilt a p labels home second initial low
  let sites := p.val.val.support.toFinset
  let first := if second then ancestor y level else ancestor x level
  by_cases h : deletionValidSiteLabels sites first initial home labels
  · have hf (i : I) : Measurable (f i) ∧ ∀ u, 0 ≤ f i u :=
      ⟨(s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen i).comp
        measurable_prodMk_left, fun u ↦ s.warmTransportOrderedNormalizedUnary_nonneg t all hAll hFrozen v r reg
          clearance cap visitors fill i (a, u)⟩
    have ht (e : Fin p.val.val.length) :
        Measurable (targets a p labels low e) ∧ ∀ u, 0 ≤ targets a p labels low e u := by
      refine ⟨(s.measurable_warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
        _ _ _ low).comp measurable_prodMk_left, ?_⟩
      intro u
      exact div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (integral_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one)))
    have hg (i : I) : Measurable (g i) ∧ ∀ u, 0 ≤ g i u := by
      have hProps := deletionRouteChanges_inherit (deletionAcceptedOrderedLabels p labels home h.2)
        f (targets a p labels low) (fun _ w ↦ Measurable w ∧ ∀ u, 0 ≤ w u) hf (fun e ↦ ht e) (fun e ↦ ht e)
      change Measurable (tilt a p labels home second initial low i) ∧ _
      have hh : deletionValidSiteLabels p.val.val.support.toFinset
          (if second then ancestor y level else ancestor x level) initial home labels := h
      simp only [g, warmTransportCommonAcceptedTilt, dite_eq_left hh, deletionAcceptedEdgeTilt]
      cases second
      · exact hProps.1 i
      · exact hProps.2 i
    have hb : MeasurableSet {z : X × X | bad z.1 z.2} :=
      measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
    -- Measurability and positivity here do not require the partition lower bounds.
    have hWeightCore (u : I → X → ℝ) (hu : ∀ i, Measurable (u i) ∧ ∀ x, 0 ≤ u i x) :
        Measurable (deletionCompleteGibbsWeight bad u) ∧ ∀ z, 0 ≤ deletionCompleteGibbsWeight bad u z := by
      let A : Set (I → X) := openArmClosedAllowed Set.univ {p : X × X | ¬ bad p.1 p.2}
      have hA : MeasurableSet A := measurableSet_openArmClosedAllowed MeasurableSet.univ hb.compl
      rw [show deletionCompleteGibbsWeight bad u = A.indicator (fun z ↦ ∏ i, u i (z i)) from by
        funext z
        rw [deletionCompleteGibbsWeight_eq_indicator, indicator_apply]
        simp [A, openArmClosedAllowed]]
      exact ⟨(Finset.measurable_prod _ (fun i _ ↦ (hu i).1.comp (measurable_pi_apply i))).indicator hA,
        indicator_nonneg (fun z _ ↦ Finset.prod_nonneg fun i _ ↦ (hu i).2 (z i))⟩
    let F := deletionCompleteGibbsWeight bad f
    let G := deletionCompleteGibbsWeight bad g
    let S := sites.image labels
    let split := splitConfinedGroups (fun _ : I ↦ X) S
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure X))
    have hF := hWeightCore f hf
    have hG := hWeightCore g hg
    have hFZ : Measurable (fun y ↦ ∫ z, F (split.symm (y, z)) ∂μS) :=
      (hF.1.comp split.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hGZ : Measurable (fun y ↦ ∫ z, G (split.symm (y, z)) ∂μS) :=
      (hG.1.comp split.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hR : Measurable (fun u ↦ deletionSectionLikelihood (fun _ : I ↦ volume) S F G u) := by
      simp_rw [deletionSectionLikelihood_eq_exteriorLikelihood]
      exact ((((hFZ.div hGZ).comp measurable_fst).mul
        ((hG.1.comp split.symm.measurable).div (hF.1.comp split.symm.measurable))).comp split.measurable)
    have hR₀ (u : I → X) : 0 ≤ deletionSectionLikelihood (fun _ : I ↦ volume) S F G u :=
      mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ hF.2 _) (integral_nonneg fun _ ↦ hG.2 _))
        (div_nonneg (hG.2 _) (hF.2 _))
    have hEq : likelihood a p labels home second initial low =
        (fun u ↦ deletionSectionLikelihood (fun _ : I ↦ volume) S F G u) := ite_eq_left h
    rw [hEq]
    exact ⟨hR, hR₀⟩
  · have hEq : likelihood a p labels home second initial low = (fun _ ↦ 1) := ite_eq_right h
    rw [hEq]
    exact ⟨measurable_const, fun _ ↦ zero_le_one⟩

/-- The actual accepted path mixture with the prescribed terminal label has
the same erased readout as the base held Gibbs law up to the square root of
the physical route encounter bound. -/
theorem warmTransportCommonAccepted_fixedHingeVariation_le
    {depth : ℕ} {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (w : Child (base ^ j)) (u : Child base), Good j w → Safe (O j w) u →
      Good (j + 1) (nextPoint base j (w, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (a : Held) (second : Bool) (initial : I)
    (hWidth : r = torusMeshWidth b.side (base ^ (level + 1))) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {upper lower q : ℝ} (hLower : 0 < lower) (hq : 0 ≤ q)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hUnary : ∀ i z, norm i (a, z) ≤ upper / r ^ 3) :
    let J := Child (base ^ (level + 1))
    let P := GoodRoutePath Good x y (level + 1)
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) (level + 1)) (anchor a i)
    let first := if second then ancestor y (level + 1) else ancestor x (level + 1)
    let sites := fun p : P ↦ p.val.val.support.toFinset
    let low := lower / r ^ 3
    let M := max upper 2 / r ^ 3
    let G := max 1 (2 / lower)
    let B := 4 * Real.pi * clearance ^ 3
    let κ := 56 * M * B + q * (2 * G - 1)
    ∀ (draw : J → PMF I),
    (∀ i j, (periodicGrid (base ^ (level + 1))).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) →
    (∀ p j, j ∈ sites p → ∀ i ∈ (draw j).support, home i = j) →
    draw first = PMF.pure initial →
    (∀ p j, j ∈ (sites p).erase first → ∀ i, (draw j).toMeasure.real {i} ≤ q) →
    M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := fun (p : P) (labels : J → I) ↦ likelihood a p labels home second initial low
    let Rmix := fun p ↦ deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure) (R p)
    let Raccept := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (level + 1)) Rmix
    let φ := @deletionRetainedRemainder I X initial
    IsProbabilityMeasure π ∧ Integrable Raccept π ∧ (∀ u, 0 ≤ Raccept u) ∧
      SignedMeasure.totalVariation
        ((π.withDensityᵥ Raccept).map φ - (π.withDensityᵥ (fun _ ↦ (1 : ℝ))).map φ) univ ≤
        ENNReal.ofReal (Real.sqrt
          (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
            (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)) := by
  intro J P home first sites low M G B κ draw hVol hHome hFirst hAtom hBudget hκ π R Rmix Raccept φ
  have hm : 0 < base ^ (level + 1) := pow_pos (by omega) _
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hUnaryM (i : I) (z : X) : norm i (a, z) ≤ M := (hUnary i z).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hBase, hProb, _, _, _, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr.le
      (fun i ↦ Eventually.of_forall (hUnaryM i)) hPart
  have hπ : IsProbabilityMeasure π := by
    dsimp only [π]
    rw [hBase]
    exact hProb
  obtain ⟨hInt, hSq, hMoment⟩ :=
    s.warmTransportCommonAcceptedRoute_secondMoment_le t all hAll hFrozen v r reg clearance cap visitors fill
      hb hj hb30 hAccept hChild hContract a second initial hWidth hs₀ hs hLower hq hPart hUnary
      draw hVol hHome hFirst hAtom hBudget hκ
  have hInt' : Integrable Raccept π := hInt
  refine ⟨hπ, hInt', ?_, ?_⟩
  · intro u
    unfold Raccept averagedDeletionLikelihood
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (acceptedRouteMass_nonneg hb hAccept hChild (level + 1) p)
      (Finset.sum_nonneg fun labels _ ↦ mul_nonneg (deletionLabelAssignmentMass_nonneg _ _)
        ((s.warmTransportCommonAcceptedLikelihood_properties t all hAll hFrozen v r reg clearance cap visitors fill
          a p labels home second initial low).2 u))
  · have hLp : MemLp (fun u ↦ Raccept u - 1) 2 π :=
      (memLp_two_iff_integrable_sq (hInt'.sub (integrable_const _)).aestronglyMeasurable).mpr hSq
    exact (deletionProjected_totalVariation_le (measurable_deletionRetainedRemainder initial) hInt'
      (integrable_const (1 : ℝ))).trans
        (ENNReal.ofReal_le_ofReal ((integral_abs_le_sqrt_secondMoment hLp).trans (Real.sqrt_le_sqrt hMoment)))

/-- Use the actual measured unary terminal draw and uniform interior draws
on the rounded mesh. Fixing a positive atom of the distinguished terminal
gives the physical home support and collision bound in the second moment. -/
theorem warmTransportRoundedCommonAccepted_fixedHingeVariation_le
    {depth : ℕ} {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (w : Child (base ^ j)) (u : Child base), Good j w → Safe (O j w) u →
      Good (j + 1) (nextPoint base j (w, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (a : Held) (second : Bool) (initial : I)
    (hWidth : r = torusMeshWidth b.side (base ^ (level + 1))) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {upper lower : ℝ} (hLower : 0 < lower)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hUnary : ∀ i z, norm i (a, z) ≤ upper / r ^ 3)
    {nominal η β βMin t₀ quota δ γ : ℝ} (hNominal : 0 < nominal) (hr : nominal ≤ r)
    (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β) (ht₀ : 0 < t₀) (hTime : β ≤ t₀ * r ^ 2)
    (hQuota : 0 < quota) (hδ : 0 < δ) (hγ : 0 < γ)
    (region : Child (base ^ (level + 1)) → Set X) :
    let J := Child (base ^ (level + 1))
    let P := GoodRoutePath Good x y (level + 1)
    let start := ancestor x (level + 1)
    let finish := ancestor y (level + 1)
    let first := if second then finish else start
    let cell := torusMeshCell b.side (m := base ^ (level + 1))
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let siteDraw := s.warmTransportOrderedSitePMF t all hAll hFrozen v r reg clearance cap visitors fill
      α cell region (measurableSet_torusMeshCell b.side) start finish
      (div_nonneg hη.le (Nat.cast_nonneg _)) a
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) (level + 1)) (anchor a i)
    let eligible := fun j ↦ s.warmTransportOrderedHomeLabels t all hAll hFrozen (cell j) a
    let sites := fun p : P ↦ p.val.val.support.toFinset
    let low := lower / r ^ 3
    let M := max upper 2 / r ^ 3
    let G := max 1 (2 / lower)
    let B := 4 * Real.pi * clearance ^ 3
    let c := η * βMin / (3 * t₀)
    let q := max (2 / (quota * c)) (2 / (δ * (γ * c))) / nominal
    let κ := 56 * M * B + q * (2 * G - 1)
    (∀ j, j = start ∨ j = finish → γ * r ^ 3 ≤ (volume : Measure X).real (region j)) →
    (∀ j, j = start ∨ j = finish → δ / 2 ≤ deletionLabelWeight
      (s.warmTransportOrderedEndpointLabelWeight t all hAll hFrozen v r reg clearance cap visitors fill
        α (cell j) (region j)) a) →
    (∀ p j, j ∈ sites p → j ≠ start → j ≠ finish → quota * α * r ^ 3 / 2 ≤ ((eligible j).card : ℝ)) →
    0 < (siteDraw first).toMeasure.real {initial} →
    (∀ i j, (periodicGrid (base ^ (level + 1))).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) →
    M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := fun (p : P) (labels : J → I) ↦ likelihood a p labels home second initial low
    let draw := deletionConditionedSitePMF siteDraw first initial
    let Rmix := fun p ↦ deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure) (R p)
    let Raccept := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (level + 1)) Rmix
    let φ := @deletionRetainedRemainder I X initial
    IsProbabilityMeasure π ∧ Integrable Raccept π ∧ (∀ u, 0 ≤ Raccept u) ∧
      SignedMeasure.totalVariation
        ((π.withDensityᵥ Raccept).map φ - (π.withDensityᵥ (fun _ ↦ (1 : ℝ))).map φ) univ ≤
        ENNReal.ofReal (Real.sqrt
          (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
            (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)) := by
  intro J P start finish first cell α siteDraw home eligible sites low M G B c q κ
    hVolume hTerminal hSupply hInitial hEdges hBudget hκ π R draw Rmix Raccept φ
  have hm : 0 < base ^ (level + 1) := pow_pos (by omega) _
  have hr₀ := hNominal.trans_le hr
  have hUnaryM (i : I) (z : X) : norm i (a, z) ≤ M := (hUnary i z).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨_, _, hf, _, _, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr₀.le
      (fun i ↦ Eventually.of_forall (hUnaryM i)) hPart
  obtain ⟨hSite, hDraw⟩ :=
    s.warmTransportRoundedConditionedSitePMF_properties t all hAll hFrozen v r reg clearance cap visitors fill a
      hm hWidth hNominal hr hη hβMin hβ ht₀ hTime hQuota hδ hγ start finish region hVolume
      (fun i ↦ hf.normalized i ()) (fun i ↦ hf.integrable i ()) hTerminal
  have hPositive : 0 < (siteDraw first).toMeasure {initial} :=
    pos_iff_ne_zero.mpr fun hz ↦ hInitial.ne' (by rw [measureReal_def, hz, ENNReal.toReal_zero])
  have hSelected (p : P) := hDraw (sites p) (hSupply p) second initial (hSite first ▸ hPositive)
  have hq : 0 ≤ q := by dsimp [q, c]; positivity
  exact s.warmTransportCommonAccepted_fixedHingeVariation_le t all hAll hFrozen v r reg clearance cap visitors fill
    hb hj hb30 hAccept hChild hContract a second initial hWidth hs₀ hs hLower hq hPart hUnary draw hEdges
    (fun p ↦ (hSelected p).2.1) (by simp [draw, first, start, finish, deletionConditionedSitePMF])
    (fun p ↦ (hSelected p).2.2) hBudget hκ

/-- The actual terminal atom, multiplied by the total unary hit mass,
recovers its individual unary weight. This is the weighting required
when combining the fixed-hinge estimates. -/
theorem warmTransportOrderedSitePMF_terminal_mul_mass
    (a : Held) (α : ℝ) (hα : 0 ≤ α) (cell region : Child (base ^ level) → Set X)
    (hCell : ∀ j, MeasurableSet (cell j)) (start finish j : Child (base ^ level))
    (hj : j = start ∨ j = finish)
    (hDenom : 0 < α * (volume : Measure X).real (region j))
    (hIntensity : 0 < deletionLabelWeight
      (s.warmTransportOrderedEndpointLabelWeight t all hAll hFrozen v r reg clearance cap visitors fill
        α (cell j) (region j)) a)
    (i : I) :
    let labels := s.warmTransportOrderedHomeLabels t all hAll hFrozen (cell j) a
    let q (i : I) := ∫ z in region j, norm i (a, z)
    let draw := s.warmTransportOrderedSitePMF t all hAll hFrozen v r reg clearance cap visitors fill
      α cell region hCell start finish hα a
    (∑ l ∈ labels, q l) * (draw j).toMeasure.real {i} = if i ∈ labels then q i else 0 := by
  intro labels q draw
  have hZ : 0 < ∑ l ∈ labels, q l := by
    rw [s.deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t all hAll hFrozen v r reg clearance
      cap visitors fill, deletionEndpointIntensity] at hIntensity
    simpa only [labels, q] using (div_pos_iff_of_pos_right hDenom).mp hIntensity
  have hKernel := s.warmTransportOrderedSitePMF_toMeasure t all hAll hFrozen v r reg clearance cap visitors fill
    α cell region hCell start finish hα a j
  change (∑ l ∈ labels, q l) * (s.warmTransportOrderedSitePMF t all hAll hFrozen v r reg clearance cap visitors fill
    α cell region hCell start finish hα a j).toMeasure.real {i} = _
  rw [hKernel, warmTransportOrderedSiteLabelKernel, ite_eq_left hj,
    s.warmTransportOrderedTerminalLabelKernel_real_singleton t all hAll hFrozen v r reg clearance cap visitors fill
      hα (cell j) (region j) (hCell j) hDenom.ne' a hIntensity i, deletionEndpointLabelProbability]
  by_cases hi : i ∈ labels
  · have hi' : i ∈ s.warmTransportOrderedHomeLabels t all hAll hFrozen (cell j) a := hi
    rw [ite_eq_left hi', ite_eq_left hi]
    change (∑ l ∈ labels, q l) * (q i / ∑ l ∈ labels, q l) = q i
    field_simp
  · have hi' : i ∉ s.warmTransportOrderedHomeLabels t all hAll hFrozen (cell j) a := hi
    rw [ite_eq_right hi', ite_eq_right hi, mul_zero]

end
end BoseEinstein.OpenArmWholePeriodStitch

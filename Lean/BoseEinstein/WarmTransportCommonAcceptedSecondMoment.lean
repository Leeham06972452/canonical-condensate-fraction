import BoseEinstein.WarmTransportGibbsRouteLocality
import BoseEinstein.WarmTransportCommonEdgeTarget
import BoseEinstein.DeletionTransportAcceptedEdgeTilts
import BoseEinstein.DeletionTransportSubperiodAcceptedEdgeBounds
import BoseEinstein.WarmTransportRoundedCollision

/-! The physical accepted warm route mixture with common threshold edge targets. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000
attribute [local irreducible] warmTransportOrderedNormalizedUnary warmTransportCommonEdgeTarget torusDistance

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
local notation "edge" => s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill

variable {base level : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop} {x y : ℕ → Child base}

/-- Every edge uses the source mesh cell and the same two incident
physical unaries in both changes. -/
def warmTransportCommonAcceptedTarget (a : Held) (p : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (low : ℝ) (j : Fin p.val.val.length) : X → ℝ :=
  edge (deletionAcceptedOrderedSites p j.castSucc) (labels (deletionAcceptedOrderedSites p j.castSucc))
    (labels (deletionAcceptedOrderedSites p j.succ)) low a

local notation "targets" =>
  s.warmTransportCommonAcceptedTarget t all hAll hFrozen v r reg clearance cap visitors fill

/-- The exact full-fibre tilt for one valid accepted draw. The distinguished
terminal unary remains in place in its respective change. -/
def warmTransportCommonAcceptedTilt (a : Held) (p : GoodRoutePath Good x y level)
    (labels : Child (base ^ level) → I) (home : I → Child (base ^ level)) (second : Bool)
    (initial : I) (low : ℝ) : I → X → ℝ :=
  let f := fun i u ↦ norm i (a, u)
  if h : deletionValidSiteLabels p.val.val.support.toFinset
      (if second then ancestor y level else ancestor x level) initial home labels then
    deletionAcceptedEdgeTilt p labels home second initial h f (targets a p labels low)
  else f

local notation "tilt" =>
  s.warmTransportCommonAcceptedTilt t all hAll hFrozen v r reg clearance cap visitors fill

/-- The product-overlap calculation on the physical warm Gibbs fibre.
The radius-30 bound controls geometric encounters, and the actual site
atom cap controls repeated labels away from the fixed endpoint. -/
theorem warmTransportCommonAcceptedRoute_secondMoment_le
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
    let f := fun i z ↦ norm i (a, z)
    let F := deletionCompleteGibbsWeight bad f
    let baseLaw := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let R := fun (p : P) (labels : J → I) ↦
      if deletionValidSiteLabels (sites p) first initial home labels then
        deletionSectionLikelihood (fun _ : I ↦ volume) ((sites p).image labels) F
          (deletionCompleteGibbsWeight bad (tilt a p labels home second initial low)) else fun _ ↦ 1
    let Rmix := fun p ↦ deletionSampledLabelLikelihood (fun j ↦ (draw j).toMeasure) (R p)
    let Raccept := averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (level + 1)) Rmix
    Integrable Raccept baseLaw ∧ Integrable (fun u ↦ (Raccept u - 1) ^ 2) baseLaw ∧
      (∫ u, (Raccept u - 1) ^ 2 ∂baseLaw) ≤
        Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
          (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1 := by
  intro J P home first sites low M G B κ draw hVolume hDraw hFirst hAtom hBudget hκ f F baseLaw R Rmix Raccept
  have hm : 0 < base ^ (level + 1) := pow_pos (by omega) _
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hG : 1 ≤ G := le_max_left _ _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLow : 0 < low := by dsimp [low]; positivity
  have hUnaryM (i : I) (z : X) : f i z ≤ M :=
    (hUnary i z).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _))
  obtain ⟨hLaw, hProb, hf, hSupport, hCap, hExt⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr.le
      (fun i ↦ Eventually.of_forall (hUnaryM i)) hPart
  have hCell (i : I) : anchor a i ∈ torusMeshCell b.side (home i) := mem_torusRouteHome _ hm _
  have hEdgeUpper (p : P) (labels : J → I) (e : Fin p.val.val.length) (z : X)
      (he : r ^ 3 / 2 ≤ (volume : Measure X).real
        (domain (deletionAcceptedOrderedSites p e.castSucc) (labels (deletionAcceptedOrderedSites p e.castSucc))
          (labels (deletionAcceptedOrderedSites p e.succ)) low a)) : targets a p labels low e z ≤ M := by
    let A := domain (deletionAcceptedOrderedSites p e.castSucc) (labels (deletionAcceptedOrderedSites p e.castSucc))
      (labels (deletionAcceptedOrderedSites p e.succ)) low a
    have hA : MeasurableSet A := measurable_prodMk_left
      (s.measurableSet_warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
        (deletionAcceptedOrderedSites p e.castSucc) (labels (deletionAcceptedOrderedSites p e.castSucc))
        (labels (deletionAcceptedOrderedSites p e.succ)) low)
    have hPos := (show 0 < r ^ 3 / 2 by positivity).trans_le he
    unfold warmTransportCommonAcceptedTarget warmTransportCommonEdgeTarget deletionNormalizedDensity
    change A.indicator (fun _ ↦ (1 : ℝ)) z / (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x) ≤ M
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
    have hInd : A.indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 := indicator_le_self' (fun _ _ ↦ zero_le_one) z
    calc
      _ ≤ 1 / (volume : Measure X).real A := div_le_div_of_nonneg_right hInd hPos.le
      _ ≤ 1 / (r ^ 3 / 2) := one_div_le_one_div_of_le (by positivity) he
      _ = 2 / r ^ 3 := by field_simp
      _ ≤ M := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _)
  have hTilt (p : P) (labels : J → I) (hValid : deletionValidSiteLabels (sites p) first initial home labels) :
      let g := tilt a p labels home second initial low
      DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i) ∧
      (∀ i ∉ (sites p).image labels, g i = f i) ∧ g initial = f initial ∧ ∀ i z, g i z ≤ G * f i z := by
    intro g
    have hEdge (e : Fin p.val.val.length) :
        Measurable (targets a p labels low e) ∧ (∫ z, targets a p labels low e z) = 1 ∧
        (∀ z, 0 ≤ targets a p labels low e z ∧ targets a p labels low e z ≤ M) ∧
        ∀ z, targets a p labels low e z ≤ G * f (labels (deletionAcceptedOrderedSites p e.castSucc)) z ∧
          targets a p labels low e z ≤ G * f (labels (deletionAcceptedOrderedSites p e.succ)) z := by
      let source := deletionAcceptedOrderedSites p e.castSucc
      let i := labels source
      let j := labels (deletionAcceptedOrderedSites p e.succ)
      have hSource : home i = source := hValid.2 _ (deletionAcceptedOrderedSites_mem p _)
      have hAdj : (periodicGrid (base ^ (level + 1))).Adj (home i) (home j) :=
        deletionAcceptedOrderedLabels_adj p labels home hValid.2 e
      have hVol : r ^ 3 / 2 ≤ (volume : Measure X).real (domain source i j low a) := by
        rw [← hSource]
        exact hVolume i j hAdj
      have hMeas : Measurable (targets a p labels low e) :=
        (s.measurable_warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
          source i j low).comp measurable_prodMk_left
      obtain ⟨_, hNorm, hNonneg, hDom⟩ := s.warmTransportCommonEdgeTarget_domination t all hAll hFrozen
        v r reg clearance cap visitors fill source i j low a hm hLow (hWidth ▸ hVol)
      have hRatio : 2 / (torusMeshWidth b.side (base ^ (level + 1)) ^ 3 * low) ≤ G := by
        rw [← hWidth, show r ^ 3 * low = lower by dsimp [low]; field_simp]
        exact le_max_right _ _
      refine ⟨hMeas, hNorm, fun z ↦ ⟨hNonneg z, hEdgeUpper p labels e z hVol⟩, fun z ↦ ?_⟩
      exact ⟨(hDom z).1.trans (mul_le_mul_of_nonneg_right hRatio (hf.nonneg i () z)),
        (hDom z).2.trans (mul_le_mul_of_nonneg_right hRatio (hf.nonneg j () z))⟩
    have hT : DeletionGibbsUnaryBounds volume M (fun e (_ : Unit) ↦ targets a p labels low e) :=
      ⟨fun e _ ↦ (hEdge e).1, fun e _ ↦ (hEdge e).2.1, fun e _ z ↦ ((hEdge e).2.2.1 z).1,
        fun e _ ↦ Eventually.of_forall fun z ↦ ((hEdge e).2.2.1 z).2⟩
    have hValid' : deletionValidSiteLabels p.val.val.support.toFinset
        (if second then ancestor y (level + 1) else ancestor x (level + 1)) initial home labels := hValid
    simpa only [g, warmTransportCommonAcceptedTilt, dite_eq_left hValid'] using
      deletionAcceptedEdgeTilt_properties volume p labels home second initial hValid f (targets a p labels low)
        hG hf hT (fun e ↦ (hEdge e).2.2.2)
  have hCapB : 0 ≤ (cap : ℝ) * B := by positivity
  have hOne : M * B ≤ 1 / 8 := by
    push_cast at hBudget
    nlinarith only [hBudget, mul_nonneg hM hCapB]
  have hCapLoss : M * ((cap : ℝ) * B) ≤ 1 / 8 := by
    push_cast at hBudget
    nlinarith only [hBudget, mul_nonneg hM hB]
  have hTwo : M * (((2 * cap : ℕ) : ℝ) * B) ≤ 1 / 4 := by push_cast; linarith only [hCapLoss]
  let c := 1 - M * ((cap : ℝ) * B)
  let ε := 4 * M * B
  obtain ⟨hc, hGc, hDen, hLoss, hε⟩ := deletionRouteExteriorRatio_bounds (d := cap) (dExt := cap)
    hM (zero_le_one.trans hG) hB (hCapLoss.trans (by norm_num)) hTwo hOne
  let κ' := 14 * ε + q * (G / c - 1)
  have hκ' : κ' ≤ κ := by
    dsimp only [κ', ε, κ]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hGc 1) hq
    linarith only [h]
  have hScale : 0 ≤ (379 * (base : ℝ) * 61 ^ 3) := by positivity
  have hκSmall := (mul_le_mul_of_nonneg_right hκ' hScale).trans hκ
  have hFrozenWeight (g : I → X → ℝ) : deletionFrozenTorusWeight b.side clearance (∅ : Finset Unit)
      (fun _ ↦ 0) g = deletionCompleteGibbsWeight bad g := by simp [deletionFrozenTorusWeight]
  have hExtMesh (S : Finset I) : ∀ᵐ y ∂deletionExteriorMeasure
      (Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure X)))
      (Measure.pi (fun _ : S ↦ (volume : Measure X)))
      (deletionFrozenTorusWeight b.side clearance (∅ : Finset Unit) (fun _ ↦ 0) f ∘
        (splitConfinedGroups (fun _ : I ↦ X) S).symm),
      ∀ i : S, (deletionRouteLocalCenters b.side (torusMeshWidth b.side (base ^ (level + 1))) S
        (∅ : Finset Unit) (fun _ ↦ 0) y (anchor a i)).card ≤ cap := by
    rw [hFrozenWeight, ← hWidth]
    exact hExt S
  have hResult := deletionAcceptedTorusMixture_secondMoment_le hb hj hb30 hAccept hChild hContract
    b.side clearance hs₀ (hWidth ▸ hs) first initial home (anchor a) hCell (∅ : Finset Unit) (fun _ ↦ 0)
    f hM (show 0 ≤ ε by dsimp [ε]; positivity) hε hG hq
    (fun _ ↦ draw) (fun p labels ↦ tilt a p labels home second initial low)
    (fun p ↦ deletionAcceptedEndpoint_mem p second) (fun _ ↦ hFirst) hDraw hAtom
    hf (hWidth ▸ hSupport) (fun p labels h ↦ (hTilt p labels h).1)
    (fun p labels h ↦ (hTilt p labels h).2.1) (fun p labels h ↦ (hTilt p labels h).2.2.1)
    (fun p labels h ↦ (hTilt p labels h).2.2.2) (hWidth ▸ hCap)
    hExtMesh (by simpa only [hFrozenWeight] using hProb) hc hDen hLoss hκSmall
  dsimp only [baseLaw]
  rw [hLaw]
  have hContract₀ := sub_pos.mpr hContract
  have hBound := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ' hScale)
    (show 0 ≤ 54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1 by positivity))
  simp only [hFrozenWeight] at hResult
  exact ⟨hResult.1, hResult.2.1, hResult.2.2.trans (sub_le_sub_right hBound 1)⟩

end
end BoseEinstein.OpenArmWholePeriodStitch

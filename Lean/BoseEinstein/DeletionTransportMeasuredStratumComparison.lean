import BoseEinstein.DeletionTransportCanonicalRouteExterior
import BoseEinstein.DeletionTransportFrozenStratumComparison
import BoseEinstein.DeletionTransportTorusEndpointPMF

/-! # Canonical terminal comparison on the measured subperiod stratum -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory OpenArmFreezeContext Set
open scoped Classical ENNReal

open private deletionTorusBase_probability from BoseEinstein.DeletionTransportSubperiodCanonicalComparison
open private deletionCanonicalUniformRouteLaw_congr from BoseEinstein.DeletionTransportFrozenStratumComparison

noncomputable section

variable (b : Box) (v : Interaction) {β : ℝ} (hβ : 0 < β)
  (τ σ : Equiv.Perm (Fin b.particles)) (tag : SubperiodRemainderTag b)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "F" => tag.frozen
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Left" =>
  CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b F tag.selection) tag.leftAssignment
local notation "paired" => canonicalSubperiodPairedArmFactor b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => canonicalSubperiodRouteUnary b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "density" => canonicalSubperiodRecordedArmDensity b v hβ τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "arm" => canonicalSubperiodRouteArm b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F

set_option maxHeartbeats 1600000 in
/-- Compare the two endpoint samplers at a fixed physical subperiod
stratum, after fixing the original root name and uniformly assigning
the surviving free names. The Gibbs base is the actual retained
conditional, the weights are the common accepted refinements, and both
changes use the normalized physical edge targets. -/
theorem canonicalSubperiodMeasuredStratum_terminalTV_le
    {base depth j : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop}
    {O : (i : ℕ) → Child (base ^ i) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hj : j < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ i < depth, ∀ (w : Child (base ^ i)) (u : Child base), Good i w → Safe (O i w) u →
      Good (i + 1) (nextPoint base i (w, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hRadius : radius = torusMeshWidth b.side (base ^ (j + 1)))
    (e : Obs) (u : Live → Pos) (hu : ∀ i, paired e i (u i) ≠ 0)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := β) F e)
    (R : Finset Live) (home : R → Child (base ^ (j + 1)))
    (hHome : ∀ i, anchor e i.val 0 ∈ torusMeshCell b.side (home i))
    (hRetained : ∀ i : R, torusDistance b.side (anchor e i.val 0) (anchor e i.val 1) ≤ radius)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {c C q : ℝ} (hc : 0 < c) (hC : 0 < C) (hq : 0 ≤ q)
    (hUpper : ∀ (i : R) d z, density (arm i.val d) (e, z) ≤ ENNReal.ofReal (C / radius ^ 3))
    (hLower : ∀ (i : R) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance e →
      torusDistance b.side (anchor e i.val d) z ≤ 4 * radius →
      ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i.val d) (e, z))
    (k : R ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos)
    (recorded : CanonicalSubperiodRecordedLiveMark b F tag.selection → Pos)
    (endpoint : Bool → PMF R)
    (draw : GoodRoutePath Good x y (j + 1) → Child (base ^ (j + 1)) → PMF R)
    (hEndpoint : ∀ two p, draw p (if two then ancestor y (j + 1) else ancestor x (j + 1)) = endpoint two)
    (hDraw : ∀ p, ∀ a ∈ p.val.val.support.toFinset, ∀ i ∈ (draw p a).support, home i = a)
    (hAtom : ∀ p, ∀ a ∈ p.val.val.support.toFinset, ∀ i, (draw p a).toMeasure.real {i} ≤ q) :
    let μ : Measure Pos := volume
    let μR := Measure.pi (fun _ : R ↦ μ)
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant c C
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    let D := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let κ := 14 * (4 * M * vBall) + q * (ratio / D - 1)
    let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
    let underlying := canonicalSubperiodRetainedUnary b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e
    let π := deletionExteriorConditional μR (deletionRetainedPositionWeight R bad underlying)
      (fun i : {i // i ∉ R} ↦ u i.val)
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let moment := Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
      (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1
    let bound := ENNReal.ofReal (Real.sqrt moment)
    ∃ hπ : IsFiniteMeasure π,
      let B (i : R) := @deletionCanonicalUniformRouteLaw R b tag k i held e recorded π hπ
      ((∑ i, (endpoint false).toMeasure.real {i} • B i) - ∑ i, (endpoint true).toMeasure.real {i} • B i).totalVariation
        Set.univ ≤ bound + ENNReal.ofReal (6 * M * (anchorCap : ℝ) * vBall) + bound := by
  intro μ μR vBall G M ratio D κ bad underlying π hOuter hInner hOne hκ moment bound
  have hm : 0 < base ^ (j + 1) := pow_pos (by omega) _
  have hr : 0 < radius := by rw [hRadius]; exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM : 0 ≤ M := div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) (by positivity)
  obtain ⟨hMass, hf, hSupp, hRatio, hTarget⟩ := canonicalSubperiodRouteEnvironment_bounds b v hβ τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill hm hRadius e u hu hPins R home
    hHome hRetained hs hsr hCell hc hC hUpper hLower
  let f (i : R) := raw e i.val
  let fixed := (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
  let center := Sum.elim (fun j : F ↦ e.1.2 j) (fun j : {i // i ∉ R} ↦ u j.val)
  let W := deletionFrozenTorusWeight b.side clearance fixed center f
  let a (i : R) := anchor e i.val 0
  let target (h : Child (base ^ (j + 1))) := canonicalSubperiodRouteEdgeTarget b F clearance e R u h
  have hCap (i : R) : (deletionTorusAnchorNeighbors b.side a (50 * radius) i).card ≤ anchorCap := by
    let emb : R ↪ Live := ⟨Subtype.val, Subtype.val_injective⟩
    have hEq : deletionTorusAnchorNeighbors b.side a (50 * radius) i =
        (Finset.univ : Finset R).filter (fun j ↦ torusDistance b.side
          (canonicalSubperiodRouteAnchor b τ σ F e i.val)
          (canonicalSubperiodRouteAnchor b τ σ F e (emb j)) ≤ 50 * radius) := by
      ext j
      simp [a, emb, canonicalSubperiodRouteArmAnchor_zero]
    rw [hEq]
    exact canonicalSubperiodRouteAnchor_count_le b v hβ τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill emb e (u i.val) i.val (hu i.val) le_rfl
  have hCount (i : R) : (fixed.filter fun j ↦ torusDistance b.side (a i) (center j) ≤ 7 * radius).card ≤
      visitorCap + anchorCap := by
    let labels : (F ⊕ {i // i ∉ R}) ↪ (F ⊕ Live) :=
      (Function.Embedding.refl F).sumMap ⟨Subtype.val, Subtype.val_injective⟩
    refine (Finset.card_le_card_of_injOn labels (t := (Finset.univ : Finset (F ⊕ Live)).filter fun j ↦
      torusDistance b.side (a i) (Sum.elim (fun j : F ↦ e.1.2 j) u j) ≤ 7 * radius)
      ?_ labels.injective.injOn).trans ?_
    · intro j hj
      apply Finset.mem_filter.mpr
      cases j <;> exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · exact card_canonicalSubperiodRouteCenters_le b v hβ τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill e hPins u hu i.val hr
  have hMask : deletionRetainedFixedAllowed b.side fixed center clearance ⊆
      canonicalSubperiodFixedAllowed b F clearance e := by
    rw [canonicalSubperiodFixedAllowed_eq_routeMask]
    intro z hz
    change z ∉ ⋃ j ∈ fixed, deletionTorusExclusionBall b.side (center j) clearance at hz
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hz ⊢
    rintro ⟨j, _, hj⟩
    exact hz ⟨Sum.inl j, Finset.mem_univ _, hj⟩
  have hfPoint (i : R) (z : Pos) : f i z ≤ M := by
    have h := canonicalSubperiodRouteUnary_bounds b v hβ τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill hm hRadius e i.val (home i) (hHome i) (hRetained i) fixed center hs hsr
      hMask hc hC (hUpper i) (hLower i) (hCount i) hCell
    exact ((h.2.2.2.2.1 z).2).trans
      (div_le_div_of_nonneg_right (le_max_left G 2) (by positivity))
  have hT (i i' : R) (he : (periodicGrid (base ^ (j + 1))).Adj (home i) (home i')) :
      Measurable (target (home i)) ∧ (∫ u, target (home i) u ∂μ) = 1 ∧
        (∀ u, 0 ≤ target (home i) u ∧ target (home i) u ≤ M) ∧
        (∀ u, target (home i) u ≤ ratio * f i u ∧ target (home i) u ≤ ratio * f i' u) ∧
        (∀ u, target (home i) u ≠ 0 → u ∈ deletionRetainedFixedAllowed b.side fixed center clearance) := by
    obtain ⟨hMeas, hNorm, hUpper, hDom, hS⟩ := hTarget i i' he
    exact ⟨hMeas, hNorm, hUpper, hDom, fun z hz ↦ (hS z hz).2⟩
  have hExt (S : Finset R) := canonicalSubperiodFrozenTorusRoute_exteriorCap_ae b v hβ τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill e hPins hr R (fun i ↦ u i.val)
    (fun i ↦ hu i.val) S hf
  have hπeq : π = μR.withDensity (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity μR W z)) :=
    canonicalSubperiodRetainedConditional_eq_frozenTorusWeight b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill R e (fun j ↦ u j.val) (fun i ↦ (hMass i).ne')
  have hv : 0 ≤ vBall := by dsimp [vBall]; positivity
  obtain ⟨hD, _, hSmall, hη, hηHalf⟩ := deletionRouteExteriorRatio_bounds hM
    (zero_le_one.trans hRatio) hv hOuter hInner hOne
  let mask := deletionRetainedFixedAllowed b.side fixed center clearance
  let f' (i : R) := deletionNormalizedDensity μ (mask.indicator (f i))
  obtain ⟨hFixedMass, hf', _, hSupp', _⟩ := deletionTorusFixedMask_normalized_bounds b.side a
    fixed center f hs hsr hM hf hfPoint hSupp hCount hD
  have hNorm : deletionNormalizedDensity μR W =
      deletionNormalizedDensity μR (deletionCompleteGibbsWeight bad f') := by
    have hWeight (w : R → Pos) : W w = (∏ i, ∫ x, mask.indicator (f i) x ∂μ) *
        deletionCompleteGibbsWeight bad f' w := by
      have hUnary (i : R) : mask.indicator (f i) (w i) = (∫ x, mask.indicator (f i) x ∂μ) * f' i (w i) := by
        dsimp [f', deletionNormalizedDensity]
        rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (hD.trans_le (hFixedMass i).1).ne']
      change deletionCompleteGibbsWeight bad (fun i ↦ mask.indicator (f i)) w = _
      rw [deletionCompleteGibbsWeight_eq_indicator, deletionCompleteGibbsWeight_eq_indicator]
      split
      · simp_rw [hUnary, Finset.prod_mul_distrib]
      · rw [mul_zero]
    rw [show W = fun w ↦ (∏ i, ∫ x, mask.indicator (f i) x ∂μ) *
      deletionCompleteGibbsWeight bad f' w from funext hWeight]
    funext w
    have hNE : (∏ i, ∫ x, mask.indicator (f i) x ∂μ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hD.trans_le (hFixedMass i).1).ne'
    exact deletionNormalizedDensity_const_mul μR (deletionCompleteGibbsWeight bad f') hNE w
  have hπNorm : π = μR.withDensity (fun z ↦ ENNReal.ofReal
      (deletionNormalizedDensity μR (deletionCompleteGibbsWeight bad f') z)) := by rw [hπeq, hNorm]
  have hProb : IsProbabilityMeasure π := hπNorm ▸ deletionTorusBase_probability b.side a f'
    hs hsr (div_nonneg hM hD.le) hf' hSupp' hCap hSmall hη (hηHalf.trans_lt (by norm_num))
  have hFin : IsFiniteMeasure π := ⟨hProb.measure_univ.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hFin, ?_⟩
  let π' := μR.withDensity (fun z ↦ ENNReal.ofReal (deletionNormalizedDensity μR W z))
  have hFin' : IsFiniteMeasure π' := (show π = π' from hπeq) ▸ hFin
  have hReadout (i : R) : @deletionCanonicalUniformRouteLaw R b tag k i held e recorded π hFin =
      @deletionCanonicalUniformRouteLaw R b tag k i held e recorded π' hFin' :=
    @deletionCanonicalUniformRouteLaw_congr R b tag k i i rfl held e recorded _ _ hFin hFin' hπeq
  dsimp only
  simp only [hReadout]
  have h := canonicalFrozenStratumTerminal_totalVariation_le b tag hb hj hb30 hAccept hChild hContract
    k held e recorded fixed center a home hHome f target hs (hRadius ▸ hsr) hM hRatio hq endpoint draw
    hEndpoint hDraw hAtom hf hfPoint (hRadius ▸ hSupp) hT (hRadius ▸ hCap) (hRadius ▸ hCount)
    (fun S ↦ hRadius ▸ hExt S) (hπeq ▸ hProb) hOuter hInner hOne hκ
  exact h

end
end BoseEinstein

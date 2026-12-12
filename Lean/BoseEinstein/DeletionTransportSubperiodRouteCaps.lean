import BoseEinstein.DeletionTransportSubperiodObservedPass
import BoseEinstein.DeletionTransportSubperiodObservedPinsLaw
import BoseEinstein.DeletionTransportSubperiodObservedReach
import BoseEinstein.OpenArmCanonicalSubperiodRetainedGibbs
import BoseEinstein.OpenArmCanonicalSubperiodEndpointRegularity
import BoseEinstein.DeletionTransportConditionalTorusOverlap
import BoseEinstein.DeletionTransportRouteComparison

/-! # Physical exterior caps for subperiod route deletion -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

open private canonicalSubperiodRecordedArmWeightBundle canonicalSubperiodRecordedArmDensityBundle weightedArmMass
  from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "rec" => canonicalSubperiodArmRecord b F
local notation "paired" => canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

private def incoming (i : Live) : RemainingArm F := ⟨(i.val, 0), i.property⟩

/-- The incoming anchor is read from the original cut, independent of
the proposed position of the mark. -/
def canonicalSubperiodRouteAnchor (e : Obs) (i : Live) : Torus b.side :=
  (subperiodHalfAt e.1.1.2 0).1 ((subperiodCanonicalAssignment τ σ 0).symm i.val)

private theorem observedAnchor_eq_routeAnchor (e : Obs) (x : Torus b.side) (i : Live) :
    observedAnchor D τ σ F (rec (e, x)).1 (incoming b F i) =
      canonicalSubperiodRouteAnchor b τ σ F e i := rfl

private theorem record_mark_frozen (e : Obs) (x : Torus b.side) (i : F) (side : Fin 2) :
    (D).markPosition (rec (e, x)).1 i.val side = e.1.2 i := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
    (fun i ↦ i ∈ F)).symm (e.1.2, fun _ ↦ x) i.val = _
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

private theorem record_mark_live (e : Obs) (x : Torus b.side) (i : Live) (side : Fin 2) :
    (D).markPosition (rec (e, x)).1 i.val side = x := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
    (fun i ↦ i ∈ F)).symm (e.1.2, fun _ ↦ x) i.val = _
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

set_option maxHeartbeats 1500000 in
private theorem incoming_staticTests (e : Obs) (x : Torus b.side) (i : Live)
    (hPair : paired e i x ≠ 0) :
    let j := incoming b F i
    let a := localTorusPositionLift b.side (canonicalSubperiodRouteAnchor b τ σ F e i)
    subperiodRetainedStaticTests D F baseline fill (rec (e, x)) j
      (subperiodCanonicalAnchorTag τ σ j.val) a (deletionTerminalArmEnd b.side a x) := by
  intro j a
  let z := rec (e, x)
  let G := (D).dynamicGeometry baseline
  let A := G.allowedArms Finset.univ F (D).markPosition fill z j
  let K := canonicalSubperiodRecordedArmKernel b ht τ σ F j
  let W := canonicalSubperiodRecordedArmWeight b v (r := t) τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill j
  let pin : LabelledEndpoints ⟨1, b.side⟩ :=
    (fun _ ↦ canonicalSubperiodRouteAnchor b τ σ F e i, fun _ ↦ x)
  have hW : ∀ s ∉ A, W ((e, x), s) = 0 := by
    intro s hs
    unfold W canonicalSubperiodRecordedArmWeight canonicalSubperiodRecordedArmWeightBundle
    apply indicator_of_notMem
    exact hs
  have hFactor : canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (e, x) ≠ 0 := by
    intro h
    apply hPair
    unfold canonicalSubperiodPairedArmFactor
    rw [Fin.prod_univ_two]
    change canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill j (e, x) * _ = _
    rw [h, zero_mul]
  have hK : K (e, x) = openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val)
      b.side ht pin := by
    unfold K canonicalSubperiodRecordedArmKernel canonicalSubperiodLiftKernel
    rw [Kernel.comap_apply, Kernel.comap_apply, subperiodOuterArmEndpoint_canonical]
    congr 1
    apply Prod.ext
    · rfl
    · funext k
      exact record_mark_live b (t := t) F radius regularity clearance anchorCap visitorCap e x i 0
  have hMass : 0 < K (e, x) A := by
    by_contra! h
    have hNull : ∀ᵐ s ∂K (e, x), s ∉ A := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using le_antisymm h bot_le
    have hZero : (∫⁻ s, W ((e, x), s) ∂K (e, x)) = 0 := by
      calc
        _ = ∫⁻ _s, (0 : ℝ≥0∞) ∂K (e, x) := lintegral_congr_ae (hNull.mono hW)
        _ = _ := lintegral_zero
    apply hFactor
    unfold canonicalSubperiodRecordedArmDensity canonicalSubperiodRecordedArmDensityBundle weightedArmMass
    change _ * (∫⁻ s, W ((e, x), s) ∂K (e, x)) = _
    rw [hZero, mul_zero]
  rw [hK] at hMass
  exact subperiodRetainedStaticTests_of_positive_taggedPinnedAllowed D τ σ F baseline fill z j pin ht
    (observedAnchor_eq_routeAnchor b (t := t) τ σ F radius regularity clearance anchorCap visitorCap e x i).symm
    hMass

set_option maxHeartbeats 1300000 in
/-- The positive incoming arm factor certifies both its physical reach and
the count of original incoming anchors, even after the trajectories have
been integrated out. -/
theorem canonicalSubperiodRouteAnchor_support (e : Obs) (x : Torus b.side) (i : Live)
    (hPair : paired e i x ≠ 0) :
    torusDistance b.side (canonicalSubperiodRouteAnchor b τ σ F e i) x ≤ 6 * radius ∧
      (anchorNeighbors D τ σ F (rec (e, x)).1 (incoming b F i)).card ≤ anchorCap := by
  classical
  let j := incoming b F i
  let z := rec (e, x)
  let a := localTorusPositionLift b.side (canonicalSubperiodRouteAnchor b τ σ F e i)
  let p : CanonicalSubperiodLift b :=
    (subperiodCanonicalAnchorTag τ σ j.val, a, deletionTerminalArmEnd b.side a x, 0)
  let C := ((D).dynamicGeometry baseline).recordedContext z.1 F ((D).markPosition z.1) fill z.2
  have h := incoming_staticTests b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill e x i hPair
  have ha : openArmPhysicalAnchor b.side p = canonicalSubperiodRouteAnchor b τ σ F e i :=
    localTorusPositionProject_lift b.side _
  constructor
  · have he := h.1
    change ¬ 6 * radius < torusDistance b.side (openArmPhysicalAnchor b.side p)
      ((D).markPosition z.1 i.val 0) at he
    rw [ha, show (D).markPosition z.1 i.val 0 = x from
      record_mark_live b (t := t) F radius regularity clearance anchorCap visitorCap e x i 0] at he
    exact le_of_not_gt he
  · have hCap : (C.originalAnchors.filter (C.anchorNeighbor p)).card ≤ anchorCap := h.2.1
    apply le_trans (Finset.card_le_card_of_injOn
      (fun k : Fin b.particles ↦ (Sum.inl (k, 0) : OpenArmSubperiodVertex _ _))
      (t := C.originalAnchors.filter (C.anchorNeighbor p)) ?_ ?_) hCap
    · intro k hk
      have hDist := (Finset.mem_filter.mp hk).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_map.mpr ⟨(k, 0), Finset.mem_univ _, rfl⟩, ?_⟩
      change _ ∧ torusDistance b.side (openArmPhysicalAnchor b.side p) ((D).anchorPosition z.1 (k, 0)) ≤ _
      exact ⟨rfl, by rw [ha]; exact hDist⟩
    · intro k _ l _ he
      exact congrArg Prod.fst (Sum.inl.inj he)

/-- Any injectively indexed live list has the incoming anchor cap near
a candidate with positive paired arm weight. -/
theorem canonicalSubperiodRouteAnchor_count_le {J : Type*} [Fintype J]
    (labels : J ↪ Live) (e : Obs) (x : Torus b.side) (i : Live) (hi : paired e i x ≠ 0)
    {δ : ℝ} (hδ : δ ≤ 50 * radius) :
    ((Finset.univ : Finset J).filter (fun j ↦ torusDistance b.side
      (canonicalSubperiodRouteAnchor b τ σ F e i)
      (canonicalSubperiodRouteAnchor b τ σ F e (labels j)) ≤ δ)).card ≤ anchorCap := by
  let tag (j : J) := (subperiodCanonicalAssignment τ σ 0).symm (labels j).val
  have h := canonicalSubperiodRouteAnchor_support b v ht τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill e x i hi
  refine (Finset.card_le_card_of_injOn tag (t := anchorNeighbors D τ σ F (rec (e, x)).1
    (incoming b F i)) ?_ ?_).trans h.2
  · intro j hj
    have hDist := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDist.trans hδ⟩
  · intro j _ k _ he
    exact labels.injective (Subtype.ext ((subperiodCanonicalAssignment τ σ 0).symm.injective he))

/-- The frozen-mark clearance in the canonical Gibbs weight is the same
finite union of exclusion balls used by the route likelihood. -/
theorem canonicalSubperiodFixedAllowed_eq_routeMask (e : Obs) :
    canonicalSubperiodFixedAllowed b F clearance e =
      (⋃ k ∈ (Finset.univ : Finset F), deletionTorusExclusionBall b.side (e.1.2 k) clearance)ᶜ := by
  ext x
  simp only [canonicalSubperiodFixedAllowed, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
    Finset.mem_univ, exists_true_left, not_exists, deletionTorusExclusionBall, not_le]
  exact forall_congr' (fun k ↦ by rw [torusDistance_comm b.side x (e.1.2 k)])

/-- Applying the fixed hard mask cannot create support for a previously
zero paired arm factor. -/
theorem paired_ne_zero_of_canonicalSubperiodRetainedUnary (e : Obs) (i : Live) (x : Torus b.side)
    (h : canonicalSubperiodRetainedUnary b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i x ≠ 0) : paired e i x ≠ 0 := by
  intro he
  apply h
  simp [canonicalSubperiodRetainedUnary, indicator_apply, he]

private def frozenIncoming (k : F) : FrozenArm F := ⟨(k.val, 0), k.property⟩

/-- The incoming recorded arm realizes its frozen mark at the right
endpoint of the subperiod clock. -/
def CanonicalSubperiodFrozenIncomingPins (e : Obs) : Prop :=
  ∀ k : F, openArmPinnedSamplePath b.side t (e.2 (frozenIncoming b F k)).2 1 0 = e.1.2 k

theorem canonicalSubperiodFrozenIncomingPins_of_observed (e : Obs) (x : Torus b.side)
    (h : SubperiodObservedFrozenPins D τ σ F (rec (e, x))) :
    CanonicalSubperiodFrozenIncomingPins b (t := t) F e := by
  intro k
  have hp := h.mark (frozenIncoming b F k)
  exact hp.trans (record_mark_frozen b (t := t) F radius regularity clearance anchorCap visitorCap e x k 0)

theorem measurableSet_canonicalSubperiodFrozenIncomingPins :
    MeasurableSet {e : Obs | CanonicalSubperiodFrozenIncomingPins b (t := t) F e} := by
  simp only [CanonicalSubperiodFrozenIncomingPins, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hArm : Measurable (fun e : Obs ↦ (e.2 (frozenIncoming b F i)).2) :=
    ((measurable_pi_apply _).comp measurable_snd).snd
  have hPin : Measurable (fun e : Obs ↦ openArmPinnedSamplePath b.side t (e.2 (frozenIncoming b F i)).2 1 0) :=
    (measurable_pi_apply 0).comp ((continuous_eval_const 1).measurable.comp
      ((measurable_openArmPinnedSamplePath b.side t).comp hArm))
  exact measurableSet_eq_fun hPin ((measurable_pi_apply i).comp measurable_fst.snd)

set_option synthInstance.maxHeartbeats 120000 in
/-- The canonical exterior prior already has the incoming pins used by
the frozen exclusion centers. -/
theorem canonicalSubperiodFrozenIncomingPins_ae {l : ℝ} (hl : 0 < l) :
    ∀ᵐ e ∂canonicalSubperiodFrozenMarkPrior b l ht τ σ F,
      CanonicalSubperiodFrozenIncomingPins b (t := t) F e := by
  have := subperiodMarkExteriorPrior_isFinite b hl
  unfold canonicalSubperiodFrozenMarkPrior
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_canonicalSubperiodFrozenIncomingPins b (t := t) F
  · filter_upwards with z
    rw [canonicalSubperiodFrozenKernel, Kernel.comap_apply]
    let w := (splitSubperiodMarkExterior b F).symm (z, 0)
    have h := canonicalSubperiodObservedFrozenPins_ae b ht τ σ F 0 0 0 0 0 w
    filter_upwards [h] with a ha
    exact canonicalSubperiodFrozenIncomingPins_of_observed b (t := t) τ σ F 0 0 0 0 0 (z, a) 0 ha

set_option maxHeartbeats 1400000 in
private theorem card_frozenCenters_le (e : Obs) (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (x : Torus b.side) (i : Live) (hi : paired e i x ≠ 0) (hRadius : 0 < radius) :
    ((Finset.univ : Finset F).filter (fun k ↦
      torusDistance b.side (canonicalSubperiodRouteAnchor b τ σ F e i) (e.1.2 k) ≤ 7 * radius)).card ≤ visitorCap := by
  let j := incoming b F i
  let a := localTorusPositionLift b.side (canonicalSubperiodRouteAnchor b τ σ F e i)
  let H := subperiodLocalFrozenBath F t e.2 j (canonicalSubperiodRouteAnchor b τ σ F e i) radius
  have h := incoming_staticTests b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill e x i hi
  have hVisitors := subperiodLocalFrozenBath_staticTests D F baseline fill (rec (e, x)) j ht
    (subperiodCanonicalAnchorTag τ σ j.val) a (deletionTerminalArmEnd b.side a x) h
  have ha : deletionTerminalArmAnchor b.side a = canonicalSubperiodRouteAnchor b τ σ F e i :=
    localTorusPositionProject_lift b.side _
  have hH : H.card ≤ visitorCap := by
    have hBound := hVisitors.1
    change (subperiodLocalFrozenBath F t e.2 j (deletionTerminalArmAnchor b.side a) radius).card ≤
      visitorCap at hBound
    rwa [ha] at hBound
  refine (Finset.card_le_card_of_injOn (frozenIncoming b F) (t := H) ?_ ?_).trans hH
  · intro k hk
    obtain ⟨_, hDist⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, 1, ?_⟩
    rw [hPins k]
    linarith only [hDist, hRadius]
  · intro k _ l _ he
    exact Subtype.ext (congrArg (fun j : FrozenArm F ↦ j.val.1) he)

set_option maxHeartbeats 1000000 in
private theorem card_unfrozenCenters_le (e : Obs) (u : Live → Torus b.side)
    (hu : ∀ j, paired e j (u j) ≠ 0) (i : Live) (hRadius : 0 < radius) :
    ((Finset.univ : Finset Live).filter (fun j ↦
      torusDistance b.side (canonicalSubperiodRouteAnchor b τ σ F e i) (u j) ≤ 7 * radius)).card ≤ anchorCap := by
  let a := canonicalSubperiodRouteAnchor b τ σ F e
  refine (Finset.card_le_card ?_).trans
    (canonicalSubperiodRouteAnchor_count_le b v ht τ σ F radius regularity clearance anchorCap visitorCap
      baseline fill (Function.Embedding.refl Live) e (u i) i (hu i) le_rfl)
  intro j hj
  have hDist := (Finset.mem_filter.mp hj).2
  have hReach := (canonicalSubperiodRouteAnchor_support b v ht τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill e (u j) j (hu j)).1
  have hTri := torusDistance_triangle b.side (a i) (u j) (a j)
  rw [torusDistance_comm b.side (u j) (a j)] at hTri
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change torusDistance b.side (a i) (a j) ≤ 50 * radius
  linarith only [hDist, hReach, hTri, hRadius]

/-- All nearby physical exclusion centers on the closed cut are counted
by the visitor and incoming anchor tests, with one incoming visitor
sufficient for each frozen mark. -/
theorem card_canonicalSubperiodRouteCenters_le (e : Obs)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (u : Live → Torus b.side) (hu : ∀ j, paired e j (u j) ≠ 0) (i : Live) (hRadius : 0 < radius) :
    ((Finset.univ : Finset (F ⊕ Live)).filter (fun j ↦
      torusDistance b.side (canonicalSubperiodRouteAnchor b τ σ F e i)
        (Sum.elim (fun k : F ↦ e.1.2 k) u j) ≤ 7 * radius)).card ≤ visitorCap + anchorCap := by
  let a := canonicalSubperiodRouteAnchor b τ σ F e i
  have hSplit : ((Finset.univ : Finset (F ⊕ Live)).filter (fun j ↦
      torusDistance b.side a (Sum.elim (fun k : F ↦ e.1.2 k) u j) ≤ 7 * radius)) =
      (Finset.univ.filter (fun k : F ↦ torusDistance b.side a (e.1.2 k) ≤ 7 * radius)).disjSum
        (Finset.univ.filter (fun k : Live ↦ torusDistance b.side a (u k) ≤ 7 * radius)) := by
    ext k
    cases k <;> simp
  change ((Finset.univ : Finset (F ⊕ Live)).filter (fun j ↦
    torusDistance b.side a (Sum.elim (fun k : F ↦ e.1.2 k) u j) ≤ 7 * radius)).card ≤ _
  rw [hSplit, Finset.card_disjSum]
  exact Nat.add_le_add
    (card_frozenCenters_le b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill
      e hPins (u i) i (hu i) hRadius)
    (card_unfrozenCenters_le b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill
      e u hu i hRadius)

private theorem card_routeLocalCenters_le_of_labels {I K : Type*} [DecidableEq I] [Fintype I]
    (U : Finset I) (fixed : Finset K) (center : K → Torus b.side)
    (e : Obs) (u : Live → Torus b.side) (y : {i // i ∉ U} → Torus b.side)
    (labels : (K ⊕ {i // i ∉ U}) ↪ (F ⊕ Live))
    (hCenter : ∀ k ∈ fixed.disjSum (Finset.univ : Finset {i // i ∉ U}),
      Sum.elim center y k = Sum.elim (fun j : F ↦ e.1.2 j) u (labels k)) (i : Live) :
    (deletionRouteLocalCenters b.side radius U fixed center y
      (canonicalSubperiodRouteAnchor b τ σ F e i)).card ≤
      ((Finset.univ : Finset (F ⊕ Live)).filter (fun j ↦
        torusDistance b.side (canonicalSubperiodRouteAnchor b τ σ F e i)
          (Sum.elim (fun k : F ↦ e.1.2 k) u j) ≤ 7 * radius)).card := by
  refine Finset.card_le_card_of_injOn labels ?_ labels.injective.injOn
  intro k hk
  obtain ⟨hk, hNear⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCenter k hk ▸ hNear⟩

private theorem splitConfinedGroups_symm_exterior {I : Type*} [DecidableEq I]
    (S : Finset I) (y : {i // i ∉ S} → Torus b.side) (x : S → Torus b.side)
    (j : {i // i ∉ S}) :
    (splitConfinedGroups (fun _ : I ↦ Torus b.side) S).symm (y, x) j.val = y j := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ Torus b.side)
    (fun i ↦ i ∈ S)).symm (x, y) j.val = _
  simp [MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piEquivPiSubtypeProd_symm_apply, j.property]

private theorem splitConfinedGroups_symm_selected {I : Type*} [DecidableEq I]
    (S : Finset I) (y : {i // i ∉ S} → Torus b.side) (x : S → Torus b.side) (j : S) :
    (splitConfinedGroups (fun _ : I ↦ Torus b.side) S).symm (y, x) j.val = x j := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ Torus b.side)
    (fun i ↦ i ∈ S)).symm (x, y) j.val = _
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]

/-- The route marginal charges only sections with a positive joint
completion. Such a completion satisfies the actual arm tests and bounds
the local fixed exclusions at each route site. -/
theorem canonicalSubperiodRouteExteriorCap_ae
    (e : Obs) (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (hRadius : 0 < radius) (U : Finset Live)
    (bad : Torus b.side → Torus b.side → Prop) [DecidableRel bad]
    (f : Live → Torus b.side → ℝ)
    (hSupport : ∀ i x, f i x ≠ 0 → paired e i x ≠ 0)
    (hMeas : Measurable (deletionCompleteGibbsWeight bad f))
    (hNonneg : ∀ u, 0 ≤ deletionCompleteGibbsWeight bad f u) :
    let split := splitConfinedGroups (fun _ : Live ↦ Torus b.side) U
    let μOut := Measure.pi (fun _ : {i // i ∉ U} ↦ (volume : Measure (Torus b.side)))
    let μIn := Measure.pi (fun _ : U ↦ (volume : Measure (Torus b.side)))
    ∀ᵐ y ∂deletionExteriorMeasure μOut μIn (deletionCompleteGibbsWeight bad f ∘ split.symm),
      ∀ i : U, (deletionRouteLocalCenters b.side radius U (Finset.univ : Finset F)
        (fun k ↦ e.1.2 k) y (canonicalSubperiodRouteAnchor b τ σ F e i.val)).card ≤ visitorCap + anchorCap := by
  intro split μOut μIn
  let H := deletionCompleteGibbsWeight bad f ∘ split.symm
  filter_upwards [deletionExteriorMeasure_ae_partition_pos μOut μIn
    (hMeas.comp split.symm.measurable) (fun p ↦ hNonneg (split.symm p))] with y hy
  change 0 < ∫ x, H (y, x) ∂μIn at hy
  have hExists : ∃ x, H (y, x) ≠ 0 := by
    by_contra! h
    exact hy.ne' (by simp [h])
  obtain ⟨x, hx⟩ := hExists
  let u := split.symm (y, x)
  have hu : ∀ j, paired e j (u j) ≠ 0 := fun j ↦
    hSupport j (u j) (nonzero_of_deletionCompleteGibbsWeight bad f u hx j)
  intro i
  let labels : (F ⊕ {j // j ∉ U}) ↪ (F ⊕ Live) :=
    (Function.Embedding.refl F).sumMap ⟨Subtype.val, Subtype.val_injective⟩
  refine (card_routeLocalCenters_le_of_labels b τ σ F radius U Finset.univ (fun k ↦ e.1.2 k)
    e u y labels ?_ i.val).trans ?_
  · rintro (k | j) _
    · rfl
    · exact (splitConfinedGroups_symm_exterior b U y x j).symm
  · exact card_canonicalSubperiodRouteCenters_le b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e hPins u hu i.val hRadius

/-- After an initial retained set is chosen, the route exclusion center
list also includes the previously exposed surviving marks. Both sets of
exposed marks enter a single original anchor count. -/
theorem canonicalSubperiodRetainedRouteExteriorCap_ae
    (e : Obs) (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (hRadius : 0 < radius) (R : Finset Live)
    (z : {i // i ∉ R} → Torus b.side) (hz : ∀ j, paired e j.val (z j) ≠ 0)
    (U : Finset R) (bad : Torus b.side → Torus b.side → Prop) [DecidableRel bad]
    (f : R → Torus b.side → ℝ)
    (hSupport : ∀ i x, f i x ≠ 0 → paired e i.val x ≠ 0)
    (hMeas : Measurable (deletionCompleteGibbsWeight bad f))
    (hNonneg : ∀ u, 0 ≤ deletionCompleteGibbsWeight bad f u) :
    let split := splitConfinedGroups (fun _ : R ↦ Torus b.side) U
    let μOut := Measure.pi (fun _ : {i // i ∉ U} ↦ (volume : Measure (Torus b.side)))
    let μIn := Measure.pi (fun _ : U ↦ (volume : Measure (Torus b.side)))
    ∀ᵐ y ∂deletionExteriorMeasure μOut μIn (deletionCompleteGibbsWeight bad f ∘ split.symm),
      ∀ i : U, (deletionRouteLocalCenters b.side radius U (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
        (Sum.elim (fun k ↦ e.1.2 k) z) y
        (canonicalSubperiodRouteAnchor b τ σ F e i.val.val)).card ≤ visitorCap + anchorCap := by
  intro split μOut μIn
  let H := deletionCompleteGibbsWeight bad f ∘ split.symm
  filter_upwards [deletionExteriorMeasure_ae_partition_pos μOut μIn
    (hMeas.comp split.symm.measurable) (fun p ↦ hNonneg (split.symm p))] with y hy
  change 0 < ∫ x, H (y, x) ∂μIn at hy
  have hExists : ∃ x, H (y, x) ≠ 0 := by
    by_contra! h
    exact hy.ne' (by simp [h])
  obtain ⟨x, hx⟩ := hExists
  let w := split.symm (y, x)
  let u := (splitConfinedGroups (fun _ : Live ↦ Torus b.side) R).symm (z, w)
  have hu : ∀ j, paired e j (u j) ≠ 0 := by
    intro j
    by_cases hj : j ∈ R
    · let k : R := ⟨j, hj⟩
      change paired e k.val (u k.val) ≠ 0
      rw [show u k.val = w k from splitConfinedGroups_symm_selected b R z w k]
      exact hSupport k (w k) (nonzero_of_deletionCompleteGibbsWeight bad f w hx k)
    · let k : {j // j ∉ R} := ⟨j, hj⟩
      change paired e k.val (u k.val) ≠ 0
      rw [show u k.val = z k from splitConfinedGroups_symm_exterior b R z w k]
      exact hz k
  let left : (F ⊕ {j // j ∉ R}) ↪ (F ⊕ Live) :=
    (Function.Embedding.refl F).sumMap ⟨Subtype.val, Subtype.val_injective⟩
  let right (j : {j // j ∉ U}) : F ⊕ Live := .inr j.val.val
  let labels : ((F ⊕ {j // j ∉ R}) ⊕ {j // j ∉ U}) ↪ (F ⊕ Live) :=
    ⟨Sum.elim left right, left.injective.sumElim
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (Sum.inr.inj h))) (by
        rintro (k | j) a h
        · exact Sum.inl_ne_inr h
        · have hEq : j.val = a.val.val := Sum.inr.inj h
          exact j.property (hEq ▸ a.val.property))⟩
  intro i
  refine (card_routeLocalCenters_le_of_labels b τ σ F radius U Finset.univ (Sum.elim (fun k ↦ e.1.2 k) z)
    e u y labels ?_ i.val.val).trans ?_
  · rintro ((k | j) | a) _
    · rfl
    · exact (splitConfinedGroups_symm_exterior b R z w j).symm
    · change y a = u a.val.val
      rw [show u a.val.val = w a.val from splitConfinedGroups_symm_selected b R z w a.val]
      exact (splitConfinedGroups_symm_exterior b U y x a).symm
  · exact card_canonicalSubperiodRouteCenters_le b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e hPins u hu i.val.val hRadius

set_option maxHeartbeats 1200000 in
private theorem paired_ne_zero_of_physicalEndpointBase {l : ℝ}
    (e : Obs) (u : Live → Torus b.side)
    (hBase : canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill (e, u) ≠ 0) (i : Live) : paired e i (u i) ≠ 0 := by
  let f := canonicalSubperiodRetainedUnary b v ht τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill e
  let bad (x y : Torus b.side) := torusDistance b.side x y ≤ clearance
  rw [canonicalSubperiodPhysicalEndpointBase_eq_retainedGibbs] at hBase
  have hGibbs : deletionCompleteGibbsWeight bad f u ≠ 0 := by
    intro h
    apply hBase
    change _ * ENNReal.ofReal (deletionCompleteGibbsWeight bad f u) = 0
    rw [h, ENNReal.ofReal_zero, mul_zero]
  have hi := nonzero_of_deletionCompleteGibbsWeight bad f u hGibbs i
  exact paired_ne_zero_of_canonicalSubperiodRetainedUnary b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e i (u i) hi

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The actual weighted recorded exterior supplies both the frozen
pin compatibility and the support of every already exposed live mark.
The additional weight may be the selection weight of any positive
expansion summand. -/
theorem canonicalSubperiodRetainedOuter_supported_ae {l : ℝ} (hl : 0 < l) (R : Finset Live)
    (g : Obs × (Live → Torus b.side) → ℝ≥0∞) (hg : Measurable g) :
    let ν := canonicalSubperiodFrozenMarkPrior b l ht τ σ F
    let base := canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let P := (ν.prod volume).withDensity (fun p ↦ base p * g p)
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Torus b.side) R
    ∀ᵐ z ∂P.map (Prod.fst ∘ T),
      CanonicalSubperiodFrozenIncomingPins b (t := t) F z.1 ∧
        ∀ j : {i // i ∉ R}, paired z.1 j.val (z.2 j) ≠ 0 := by
  intro ν base P T
  let read : Obs × (Live → Torus b.side) → Obs × ({i // i ∉ R} → Torus b.side) := Prod.fst ∘ T
  let good (z : Obs × ({i // i ∉ R} → Torus b.side)) :=
    CanonicalSubperiodFrozenIncomingPins b (t := t) F z.1 ∧ ∀ j, paired z.1 j.val (z.2 j) ≠ 0
  have hMeas : MeasurableSet {z | good z} := by
    simp only [good, Set.ofPred_and, Set.ofPred_forall]
    refine ((measurableSet_canonicalSubperiodFrozenIncomingPins b (t := t) F).preimage
      measurable_fst).inter (MeasurableSet.iInter fun j ↦ ?_)
    have hPair : Measurable (fun z : Obs × ({i // i ∉ R} → Torus b.side) ↦ paired z.1 j.val (z.2 j)) :=
      Finset.measurable_prod _ fun d _ ↦
        (measurable_canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance
          anchorCap visitorCap baseline fill ⟨(j.val.val, d), j.val.property⟩).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact (measurableSet_eq_fun hPair measurable_const).compl
  have hRead : Measurable read := measurable_fst.comp T.measurable
  apply (ae_map_iff hRead.aemeasurable hMeas).mpr
  have hBase : Measurable base :=
    measurable_canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill
  have hν : IsFiniteMeasure ν := by
    have := subperiodMarkExteriorPrior_isFinite b hl
    unfold ν canonicalSubperiodFrozenMarkPrior
    infer_instance
  have hPins : ∀ᵐ p : Obs × (Live → Torus b.side) ∂ν.prod volume,
      CanonicalSubperiodFrozenIncomingPins b (t := t) F p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (canonicalSubperiodFrozenIncomingPins_ae b ht τ σ F hl)
  have hDensity : Measurable (fun p ↦ base p * g p) := hBase.mul hg
  change ∀ᵐ p ∂(ν.prod volume).withDensity (fun p ↦ base p * g p), good (read p)
  rw [ae_withDensity_iff hDensity]
  filter_upwards [hPins] with p hp hw
  refine ⟨hp, fun j ↦ ?_⟩
  have hB : base p ≠ 0 := fun h ↦ hw (by rw [h, zero_mul])
  exact paired_ne_zero_of_physicalEndpointBase b v ht τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill p.1 p.2 hB j.val

end
end BoseEinstein

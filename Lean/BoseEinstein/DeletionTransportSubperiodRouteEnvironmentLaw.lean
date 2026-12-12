import BoseEinstein.DeletionTransportSubperiodAcceptedEdgeBounds

/-! # Physical support of selected subperiod route environments -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

open private paired_ne_zero_of_physicalEndpointBase splitConfinedGroups_symm_exterior
  from BoseEinstein.DeletionTransportSubperiodRouteCaps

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

private theorem measurableSet_canonicalSubperiodRouteObservedPins :
    MeasurableSet {e : Obs | SubperiodObservedFrozenPins D τ σ F (rec (e, 0))} := by
  let z (e : Obs) := rec (e, 0)
  have hz : Measurable z := (measurable_canonicalSubperiodArmRecord b F).comp
    (measurable_id.prodMk measurable_const)
  have h : {e : Obs | SubperiodObservedFrozenPins D τ σ F (rec (e, 0))} =
      ⋂ k : FrozenArm F, {e : Obs |
        ((z e).2 k).1 = subperiodCanonicalAnchorTag τ σ k.val ∧
        openArmPinnedSamplePath b.side t ((z e).2 k).2 0 0 = (D).anchorPosition (z e).1 ((z e).2 k).1 ∧
        openArmPinnedSamplePath b.side t ((z e).2 k).2 1 0 = (D).markPosition (z e).1 k.val.1 k.val.2} := by
    ext e
    constructor
    · intro he
      exact Set.mem_iInter.mpr fun k ↦ ⟨he.assignment k, he.anchor k, he.mark k⟩
    · intro he
      have h' := Set.mem_iInter.mp he
      exact ⟨fun k ↦ (h' k).1, fun k ↦ (h' k).2.1, fun k ↦ (h' k).2.2⟩
  rw [h]
  refine MeasurableSet.iInter fun k ↦ ?_
  let draw (e : Obs) := (z e).2 k
  have hDraw : Measurable draw := (measurable_pi_apply _).comp hz.snd
  have hRead (s : Time) : Measurable (fun e ↦ openArmPinnedSamplePath b.side t (draw e).2 s 0) :=
    (measurable_pi_apply 0).comp ((continuous_eval_const s).measurable.comp
      ((measurable_openArmPinnedSamplePath b.side t).comp hDraw.snd))
  have hAnchor : Measurable (fun e ↦ (D).anchorPosition (z e).1 (draw e).1) := by
    have h : Measurable (Function.uncurry (D).anchorPosition) :=
      measurable_from_prod_countable_left
        (f := fun p : SubperiodOuterRecord b × (Fin b.particles × Fin 2) ↦ (D).anchorPosition p.1 p.2)
        (fun tag ↦ (D).measurable_anchorPosition tag)
    exact h.comp (hz.fst.prodMk hDraw.fst)
  exact (measurableSet_eq_fun hDraw.fst measurable_const).inter
    ((measurableSet_eq_fun (hRead 0) hAnchor).inter
      (measurableSet_eq_fun (hRead 1) (((D).measurable_markPosition k.val.1 k.val.2).comp hz.fst)))

set_option synthInstance.maxHeartbeats 120000 in
theorem canonicalSubperiodRouteObservedPins_ae {l : ℝ} (hl : 0 < l) :
    ∀ᵐ e ∂canonicalSubperiodFrozenMarkPrior b l ht τ σ F,
      SubperiodObservedFrozenPins D τ σ F (rec (e, 0)) := by
  have := subperiodMarkExteriorPrior_isFinite b hl
  unfold canonicalSubperiodFrozenMarkPrior
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_canonicalSubperiodRouteObservedPins b (t := t) τ σ F radius regularity clearance
      anchorCap visitorCap
  · filter_upwards with z
    rw [canonicalSubperiodFrozenKernel, Kernel.comap_apply]
    exact canonicalSubperiodObservedFrozenPins_ae b ht τ σ F radius regularity clearance anchorCap visitorCap
      ((splitSubperiodMarkExterior b F).symm (z, 0))

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Every measured selected exterior has the actual frozen pins and a
full position array of positive paired factors extending the exposed
live marks. This applies to each measurable positive expansion weight. -/
theorem canonicalSubperiodRouteEnvironment_completion_ae {l : ℝ} (hl : 0 < l) (R : Finset Live)
    (g : Obs × (Live → Torus b.side) → ℝ≥0∞) (hg : Measurable g) :
    let ν := canonicalSubperiodFrozenMarkPrior b l ht τ σ F
    let base := canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill
    let P := (ν.prod volume).withDensity (fun p ↦ base p * g p)
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Torus b.side) R
    ∀ᵐ z ∂P.map (Prod.fst ∘ T),
      SubperiodObservedFrozenPins D τ σ F (rec (z.1, 0)) ∧
        ∃ u : Live → Torus b.side, (∀ j : {i // i ∉ R}, u j.val = z.2 j) ∧
          ∀ i, paired z.1 i (u i) ≠ 0 := by
  intro ν base P T
  let μOut : Measure ({i // i ∉ R} → Torus b.side) := volume
  let μIn : Measure (R → Torus b.side) := volume
  let W (p : Obs × (Live → Torus b.side)) := base p * g p
  let w (p : (Obs × ({i // i ∉ R} → Torus b.side)) × (R → Torus b.side)) := W (T.symm p)
  have hν : IsFiniteMeasure ν := by
    have := subperiodMarkExteriorPrior_isFinite b hl
    unfold ν canonicalSubperiodFrozenMarkPrior
    infer_instance
  have hW : Measurable W := (measurable_canonicalSubperiodPhysicalEndpointBase b v l ht τ σ Finset.univ
    F radius regularity clearance anchorCap visitorCap baseline fill).mul hg
  have hw : Measurable w := hW.comp T.symm.measurable
  have hT : MeasurePreserving T (ν.prod volume) ((ν.prod μOut).prod μIn) := by
    have hS : MeasurePreserving (splitConfinedGroups (fun _ : Live ↦ Torus b.side) R) volume
        (μOut.prod μIn) := by
      simpa only [μOut, μIn, volume_pi] using
        measurePreserving_splitConfinedGroups R (fun _ : Live ↦ (volume : Measure (Torus b.side)))
    exact ((measurePreserving_prodAssoc ν μOut μIn).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id ν).prod hS)
  have hPull : W = w ∘ T := by
    funext p
    simp only [Function.comp_apply, w, MeasurableEquiv.symm_apply_apply]
  have hMap : P.map (Prod.fst ∘ T) =
      (ν.prod μOut).withDensity (fun z ↦ ∫⁻ s, w (z, s) ∂μIn) := by
    change ((ν.prod volume).withDensity W).map (Prod.fst ∘ T) = _
    rw [hPull, ← Measure.map_map measurable_fst T.measurable, map_withDensity_comp_of_preserving hT hw,
      map_fst_withDensity_prod hw]
  rw [hMap, ae_withDensity_iff hw.lintegral_prod_right']
  have hPins : ∀ᵐ z ∂ν.prod μOut, SubperiodObservedFrozenPins D τ σ F (rec (z.1, 0)) :=
    Measure.quasiMeasurePreserving_fst.ae
      (canonicalSubperiodRouteObservedPins_ae b ht τ σ F radius regularity clearance anchorCap visitorCap hl)
  filter_upwards [hPins] with z hz hInt
  refine ⟨hz, ?_⟩
  have hExists : ∃ s, w (z, s) ≠ 0 := by
    by_contra! h
    exact hInt (by simp [h])
  obtain ⟨s, hs⟩ := hExists
  let u := (splitConfinedGroups (fun _ : Live ↦ Torus b.side) R).symm (z.2, s)
  have hBase : base (z.1, u) ≠ 0 := by
    intro hZero
    apply hs
    change base (z.1, u) * g (z.1, u) = 0
    rw [hZero, zero_mul]
  exact ⟨u, splitConfinedGroups_symm_exterior b R z.2 s, fun i ↦
    paired_ne_zero_of_physicalEndpointBase b v ht τ σ F radius regularity clearance anchorCap visitorCap
      baseline fill z.1 u hBase i⟩

/-- The unique half-open mesh cell containing the point. -/
def torusRouteHome (L : SideLength) {m : ℕ} (hm : 0 < m) (x : Torus L) : Child m :=
  Classical.choose (exists_mem_torusMeshCell L hm x)

theorem mem_torusRouteHome (L : SideLength) {m : ℕ} (hm : 0 < m) (x : Torus L) :
    x ∈ torusMeshCell L (torusRouteHome L hm x) :=
  Classical.choose_spec (exists_mem_torusMeshCell L hm x)

theorem torusRouteHome_eq_iff (L : SideLength) {m : ℕ} (hm : 0 < m) (x : Torus L) (j : Child m) :
    torusRouteHome L hm x = j ↔ x ∈ torusMeshCell L j := by
  constructor
  · intro h
    exact h ▸ mem_torusRouteHome L hm x
  · intro h
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell L hm hne) (mem_torusRouteHome L hm x) h

theorem measurable_torusRouteHome (L : SideLength) {m : ℕ} (hm : 0 < m) :
    Measurable (torusRouteHome L hm) := by
  apply measurable_to_countable'
  intro j
  have hEq : torusRouteHome L hm ⁻¹' {j} = torusMeshCell L j := by
    ext x
    exact (Set.mem_singleton_iff (a := torusRouteHome L hm x)).trans (torusRouteHome_eq_iff L hm x j)
  exact hEq.symm ▸ measurableSet_torusMeshCell L j

theorem measurable_canonicalSubperiodRouteArmAnchor (i : Live) (d : Fin 2) :
    Measurable (fun e : Obs ↦ canonicalSubperiodRouteArmAnchor b τ σ F e i d) :=
  (measurable_pi_apply _).comp ((measurable_subperiodHalfAt d).fst.comp measurable_fst.fst.snd)

/-- The retained free pairs are selected by the distance of their
physical anchors, before any live endpoint is inspected. -/
def canonicalSubperiodRouteRetained (e : Obs) (free : Finset Live) : Finset Live :=
  free.filter fun i ↦ torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i 0)
    (canonicalSubperiodRouteArmAnchor b τ σ F e i 1) ≤ radius

theorem canonicalSubperiodRouteRetained_subset (e : Obs) (free : Finset Live) :
    canonicalSubperiodRouteRetained b τ σ F radius e free ⊆ free :=
  Finset.filter_subset _ _

theorem canonicalSubperiodRouteRetained_distance_le (e : Obs) (free : Finset Live)
    (i : canonicalSubperiodRouteRetained b τ σ F radius e free) :
    torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i.val 0)
      (canonicalSubperiodRouteArmAnchor b τ σ F e i.val 1) ≤ radius :=
  (Finset.mem_filter.mp i.property).2

set_option maxHeartbeats 350000 in
theorem measurableSet_mem_canonicalSubperiodRouteRetained (free : Finset Live) (i : Live) :
    MeasurableSet {e : Obs | i ∈ canonicalSubperiodRouteRetained b τ σ F radius e free} := by
  let dist (e : Obs) := torusDistance b.side
    (canonicalSubperiodRouteArmAnchor b τ σ F e i 0) (canonicalSubperiodRouteArmAnchor b τ σ F e i 1)
  have h₀ := measurable_canonicalSubperiodRouteArmAnchor b τ σ F i 0
  have h₁ := measurable_canonicalSubperiodRouteArmAnchor b τ σ F i 1
  have hDist : Measurable dist := by
    change Measurable ((fun p : Torus b.side × Torus b.side ↦ torusDistance b.side p.1 p.2) ∘
      (fun e : Obs ↦ (canonicalSubperiodRouteArmAnchor b τ σ F e i 0,
        canonicalSubperiodRouteArmAnchor b τ σ F e i 1)))
    exact (continuous_torusDistance b.side).measurable.comp (h₀.prodMk h₁)
  have hEq : {e : Obs | i ∈ canonicalSubperiodRouteRetained b τ σ F radius e free} =
      {e : Obs | i ∈ free} ∩ {e : Obs | dist e ≤ radius} :=
    Set.ext fun _ ↦ Finset.mem_filter
  rw [hEq]
  have hFree : MeasurableSet {e : Obs | i ∈ free} := MeasurableSet.const _
  exact hFree.inter (measurableSet_le hDist measurable_const)

/-- The route home of a retained pair depends only on its original
incoming anchor. -/
def canonicalSubperiodRouteHome {m : ℕ} (hm : 0 < m) (e : Obs) (i : Live) : Child m :=
  torusRouteHome b.side hm (canonicalSubperiodRouteArmAnchor b τ σ F e i 0)

theorem measurable_canonicalSubperiodRouteHome {m : ℕ} (hm : 0 < m) (i : Live) :
    Measurable (fun e : Obs ↦ canonicalSubperiodRouteHome b τ σ F hm e i) :=
  (measurable_torusRouteHome b.side hm).comp (measurable_canonicalSubperiodRouteArmAnchor b τ σ F i 0)

/-- The actual edge target reads only the observed frozen and unretained
positions. It can therefore be used without choosing a positive
completion of the retained marks. -/
def canonicalSubperiodObservedRouteEdgeTarget (R : Finset Live)
    (e : Obs) (z : {i // i ∉ R} → Torus b.side) {m : ℕ} (site : Child m) :
    Torus b.side → ℝ :=
  let allowed := deletionRetainedFixedAllowed b.side (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
    (Sum.elim (fun k : F ↦ e.1.2 k) z) clearance
  deletionEdgeTargetDensity b.side site allowed allowed

theorem canonicalSubperiodRouteEdgeTarget_of_matches (R : Finset Live)
    (e : Obs) (z : {i // i ∉ R} → Torus b.side) (u : Live → Torus b.side)
    (hu : ∀ i : {i // i ∉ R}, u i.val = z i) {m : ℕ} (site : Child m) :
    canonicalSubperiodRouteEdgeTarget b F clearance e R u site =
      canonicalSubperiodObservedRouteEdgeTarget b F clearance R e z site := by
  have hEq : (fun i : {i // i ∉ R} ↦ u i.val) = z := funext hu
  unfold canonicalSubperiodRouteEdgeTarget canonicalSubperiodRouteFixedAllowed canonicalSubperiodObservedRouteEdgeTarget
  rw [hEq]

set_option maxHeartbeats 750000 in
theorem measurable_canonicalSubperiodObservedRouteEdgeTarget (R : Finset Live)
    {m : ℕ} (site : Child m) :
    Measurable (fun p : (Obs × ({i // i ∉ R} → Torus b.side)) × Torus b.side ↦
      canonicalSubperiodObservedRouteEdgeTarget b F clearance R p.1.1 p.1.2 site p.2) := by
  let Z := Obs × ({i // i ∉ R} → Torus b.side)
  let center (z : Z) (k : F ⊕ {i // i ∉ R}) := Sum.elim (fun q : F ↦ z.1.1.2 q) z.2 k
  let allowed (z : Z) := deletionRetainedFixedAllowed b.side Finset.univ (center z) clearance
  let A := {p : Z × Torus b.side | p.2 ∈ deletionEdgeTargetSet b.side site (allowed p.1) (allowed p.1)}
  have hCenter (k : F ⊕ {i // i ∉ R}) : Measurable (fun z ↦ center z k) := by
    cases k with
    | inl k => exact (measurable_pi_apply k).comp measurable_fst.fst.snd
    | inr k => exact (measurable_pi_apply k).comp measurable_snd
  have hAllowed : MeasurableSet {p : Z × Torus b.side | p.2 ∈ allowed p.1} := by
    have hEq : {p : Z × Torus b.side | p.2 ∈ allowed p.1} =
        ⋂ k : F ⊕ {i // i ∉ R}, {p : Z × Torus b.side |
          ¬ torusDistance b.side (center p.1 k) p.2 ≤ clearance} := by
      ext p
      simp [allowed, deletionRetainedFixedAllowed, deletionTorusExclusionBall]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hD : Measurable (fun p : Z × Torus b.side ↦ torusDistance b.side (center p.1 k) p.2) := by
      change Measurable ((fun p : Torus b.side × Torus b.side ↦ torusDistance b.side p.1 p.2) ∘
        (fun p : Z × Torus b.side ↦ (center p.1 k, p.2)))
      exact (continuous_torusDistance b.side).measurable.comp
        (((hCenter k).comp measurable_fst).prodMk measurable_snd)
    exact (measurableSet_le hD measurable_const).compl
  have hA : MeasurableSet A :=
    (((measurableSet_torusMeshCell b.side site).preimage measurable_snd).inter hAllowed).inter hAllowed
  let a (p : Z × Torus b.side) := A.indicator (fun _ ↦ (1 : ℝ)) p
  have ha : Measurable a := measurable_const.indicator hA
  have hMass : Measurable (fun z ↦ ∫ x, a (z, x) ∂(volume : Measure (Torus b.side))) :=
    ha.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p : Z × Torus b.side) :
      a p = (deletionEdgeTargetSet b.side site (allowed p.1) (allowed p.1)).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    by_cases h : p ∈ A
    · exact (indicator_of_mem h _).trans
        (indicator_of_mem (show p.2 ∈ deletionEdgeTargetSet b.side site (allowed p.1) (allowed p.1) from h)
          (fun _ : Torus b.side ↦ (1 : ℝ))).symm
    · exact (indicator_of_notMem h _).trans
        (indicator_of_notMem (show p.2 ∉ deletionEdgeTargetSet b.side site (allowed p.1) (allowed p.1) from h) _).symm
  have hMeas := ha.div (hMass.comp measurable_fst)
  change Measurable (fun p : Z × Torus b.side ↦ deletionNormalizedDensity volume
    ((deletionEdgeTargetSet b.side site (allowed p.1) (allowed p.1)).indicator (fun _ ↦ (1 : ℝ))) p.2)
  convert hMeas using 1
  funext p
  change _ = a p / ∫ y, a (p.1, y)
  unfold deletionNormalizedDensity
  rw [hEq p]
  exact congrArg (_ / ·) (integral_congr_ae (ae_of_all _ fun y ↦ (hEq (p.1, y)).symm))

set_option maxHeartbeats 500000 in
theorem measurable_canonicalSubperiodRouteUnary_joint (i : Live) :
    Measurable (fun p : Obs × Torus b.side ↦ canonicalSubperiodRouteUnary b v ht τ σ F radius regularity
      clearance anchorCap visitorCap baseline fill p.1 i p.2) := by
  let q (p : Obs × Torus b.side) := (paired p.1 i p.2).toReal
  have hQ : Measurable q := by
    apply Measurable.ennreal_toReal
    exact Finset.measurable_prod _ fun d _ ↦
      measurable_canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
        clearance anchorCap visitorCap baseline fill (canonicalSubperiodRouteArm b F i d)
  have hZ : Measurable (fun e ↦ ∫ x, q (e, x) ∂(volume : Measure (Torus b.side))) :=
    hQ.stronglyMeasurable.integral_prod_right'.measurable
  exact hQ.div (hZ.comp measurable_fst)

/-- The topological support of a normalized observed edge target lies
in the compact closure of its physical source cell. -/
theorem canonicalSubperiodObservedRouteEdgeTarget_compact (R : Finset Live)
    (e : Obs) (z : {i // i ∉ R} → Torus b.side) {m : ℕ} (site : Child m) :
    let g := canonicalSubperiodObservedRouteEdgeTarget b F clearance R e z site
    IsCompact (tsupport g) ∧ tsupport g ⊆ closure (torusMeshCell b.side site) := by
  intro g
  change IsCompact (closure (Function.support g)) ∧
    closure (Function.support g) ⊆ closure (torusMeshCell b.side site)
  refine ⟨isClosed_closure.isCompact, closure_mono ?_⟩
  intro x hx
  by_contra hn
  apply hx
  have hn' : x ∉ deletionEdgeTargetSet b.side site
      (deletionRetainedFixedAllowed b.side (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
        (Sum.elim (fun k : F ↦ e.1.2 k) z) clearance)
      (deletionRetainedFixedAllowed b.side (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
        (Sum.elim (fun k : F ↦ e.1.2 k) z) clearance) := fun h ↦ hn h.1.1
  simp only [g, canonicalSubperiodObservedRouteEdgeTarget, deletionEdgeTargetDensity, deletionNormalizedDensity,
    indicator_of_notMem hn', zero_div]

end
end BoseEinstein

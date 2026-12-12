import BoseEinstein.DeletionTransportSubperiodRouteCaps
import BoseEinstein.DeletionTransportRetainedDensityFromKernels

/-! # Moving the endpoint of an actual retained subperiod arm -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere.GaussianPacking OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

open private canonicalSubperiodRecordedArmWeightBundle canonicalSubperiodRecordedArmDensityBundle weightedArmMass
  from BoseEinstein.OpenArmCanonicalSubperiodAcceptedArm
open private record_mark_frozen record_mark_live from BoseEinstein.DeletionTransportSubperiodRouteCaps
open private visibleVertices initial_congr later_congr mark_mem_of_mem_visibleVertices
  from BoseEinstein.OpenArmSubperiodFreezeEndpointLocality

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "rec" => canonicalSubperiodArmRecord b F
local notation "density" => canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "paired" => canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

def canonicalSubperiodRouteArm (i : Live) (d : Fin 2) : RemainingArm F :=
  ⟨(i.val, d), i.property⟩

/-- The original anchor of a specified arm of the retained pair. -/
def canonicalSubperiodRouteArmAnchor (e : Obs) (i : Live) (d : Fin 2) : Torus b.side :=
  (subperiodHalfAt e.1.1.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm i.val)

theorem canonicalSubperiodRouteArmAnchor_zero (e : Obs) (i : Live) :
    canonicalSubperiodRouteArmAnchor b τ σ F e i 0 = canonicalSubperiodRouteAnchor b τ σ F e i := rfl

def canonicalSubperiodRouteArmPin (e : Obs) (i : Live) (d : Fin 2) (x : Torus b.side) :
    LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ canonicalSubperiodRouteArmAnchor b τ σ F e i d, fun _ ↦ x)

private theorem canonicalSubperiodRouteArmPin_eq (e : Obs) (i : Live) (d : Fin 2) (x : Torus b.side) :
    subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ)
      (canonicalSubperiodRouteArm b F i d).val (rec (e, x)).1 =
        canonicalSubperiodRouteArmPin b τ σ F e i d x := by
  rw [subperiodOuterArmEndpoint_canonical]
  apply Prod.ext
  · rfl
  · funext k
    exact record_mark_live b (t := 0) F 0 0 0 0 0 e x i d

/-- In both phases the original tested arm factor is bounded by its
free endpoint heat globally. -/
theorem canonicalSubperiodRecordedArmDensity_le_free (j : RemainingArm F) (e : Obs) (x : Torus b.side) :
    density j (e, x) ≤ canonicalSubperiodArmHeat b t τ σ e.1.1 j.val x := by
  let K := canonicalSubperiodRecordedArmKernel b ht τ σ F j
  let w := canonicalSubperiodRecordedArmWeight b v (r := t) τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill j
  have hMass : (∫⁻ s, w ((e, x), s) ∂K (e, x)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _s, (1 : ℝ≥0∞) ∂K (e, x) := lintegral_mono fun s ↦
        canonicalSubperiodRecordedArmWeight_le_one b v (r := t) τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill j ((e, x), s)
      _ = 1 := by simp
  change canonicalSubperiodArmHeat b t τ σ e.1.1 j.val x * (∫⁻ s, w ((e, x), s) ∂K (e, x)) ≤ _
  exact mul_le_of_le_one_right bot_le hMass

set_option maxHeartbeats 1500000 in
private theorem canonicalSubperiodRouteStatic_of_support (e : Obs) (i : Live) (d : Fin 2)
    (x : Torus b.side) (h : density (canonicalSubperiodRouteArm b F i d) (e, x) ≠ 0) :
    let j := canonicalSubperiodRouteArm b F i d
    let p := canonicalSubperiodRouteArmPin b τ σ F e i d x
    let a := localTorusPositionLift b.side (p.1 0)
    subperiodRetainedStaticTests D F baseline fill (rec (e, x)) j
      (subperiodCanonicalAnchorTag τ σ j.val) a (deletionTerminalArmEnd b.side a x) := by
  intro j p a
  let z := rec (e, x)
  let G := (D).dynamicGeometry baseline
  let A := G.allowedArms Finset.univ F (D).markPosition fill z j
  let K := canonicalSubperiodRecordedArmKernel b ht τ σ F j
  let w := canonicalSubperiodRecordedArmWeight b v (r := t) τ σ Finset.univ F radius regularity
    clearance anchorCap visitorCap baseline fill j
  have hK : K (e, x) = openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j.val)
      b.side ht p := by
    unfold K canonicalSubperiodRecordedArmKernel canonicalSubperiodLiftKernel
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact congrArg _ (canonicalSubperiodRouteArmPin_eq b τ σ F e i d x)
  have hMass : 0 < K (e, x) A := by
    by_contra! hZero
    have hNull : ∀ᵐ s ∂K (e, x), s ∉ A := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using le_antisymm hZero bot_le
    have hW : (∫⁻ s, w ((e, x), s) ∂K (e, x)) = 0 := by
      calc
        _ = ∫⁻ _s, (0 : ℝ≥0∞) ∂K (e, x) := by
          apply lintegral_congr_ae
          filter_upwards [hNull] with s hs
          unfold w canonicalSubperiodRecordedArmWeight canonicalSubperiodRecordedArmWeightBundle
          apply indicator_of_notMem
          exact hs
        _ = _ := lintegral_zero
    apply h
    change _ * (∫⁻ s, w ((e, x), s) ∂K (e, x)) = _
    rw [hW, mul_zero]
  rw [hK] at hMass
  exact subperiodRetainedStaticTests_of_positive_taggedPinnedAllowed D τ σ F baseline fill z j p ht rfl hMass

private theorem canonicalSubperiodRoute_density_ne_zero (e : Obs) (i : Live) (d : Fin 2) (x : Torus b.side)
    (h : paired e i x ≠ 0) : density (canonicalSubperiodRouteArm b F i d) (e, x) ≠ 0 := by
  intro hZero
  exact h (Finset.prod_eq_zero (Finset.mem_univ d) hZero)

set_option maxHeartbeats 1700000 in
/-- Moving only the live endpoint preserves its anchor tests and its
frozen visitor tests. The new endpoint must lie within reach and outside
the original frozen-mark clearance balls. -/
theorem canonicalSubperiodRouteStatic_of_supportedPair (e : Obs) (i : Live) (d : Fin 2)
    (x₀ x : Torus b.side) (h₀ : paired e i x₀ ≠ 0)
    (hReach : torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d) x ≤ 6 * radius)
    (hAllowed : x ∈ canonicalSubperiodFixedAllowed b F clearance e) :
    let j := canonicalSubperiodRouteArm b F i d
    let a := localTorusPositionLift b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d)
    subperiodRetainedStaticTests D F baseline fill (rec (e, x)) j
      (subperiodCanonicalAnchorTag τ σ j.val) a (deletionTerminalArmEnd b.side a x) := by
  intro j a
  let z₀ := rec (e, x₀)
  let z := rec (e, x)
  let E₀ := (D).markPosition z₀.1
  let E := (D).markPosition z.1
  let dr₀ := splitArmRecord F E₀ z₀.2 (fun _ ↦ fill)
  let dr := splitArmRecord F E z.2 (fun _ ↦ fill)
  let p₀ : CanonicalSubperiodLift b :=
    (subperiodCanonicalAnchorTag τ σ j.val, a, deletionTerminalArmEnd b.side a x₀, 0)
  let p : CanonicalSubperiodLift b :=
    (subperiodCanonicalAnchorTag τ σ j.val, a, deletionTerminalArmEnd b.side a x, 0)
  let C₀ := ((D).dynamicGeometry baseline).recordedContext z₀.1 F E₀ fill z₀.2
  let C := ((D).dynamicGeometry baseline).recordedContext z.1 F E fill z.2
  let pieces₀ := openArmFrozenPieceIds (D).layout F dr₀
  let verts₀ := visibleVertices D F dr₀
  let pieces := openArmFrozenPieceIds (D).layout F dr
  let verts := visibleVertices D F dr
  have hMark (k : Live) (s : Fin 2) (y : Torus b.side) :
      (D).markPosition (rec (e, y)).1 k.val s = y :=
    record_mark_live b (t := t) F radius regularity clearance anchorCap visitorCap e y k s
  have hMarkF (k : F) (s : Fin 2) (y : Torus b.side) :
      (D).markPosition (rec (e, y)).1 k.val s = e.1.2 k :=
    record_mark_frozen b (t := t) F radius regularity clearance anchorCap visitorCap e y k s
  have hA : ∀ tag, (D).anchorPosition z₀.1 tag = (D).anchorPosition z.1 tag := fun _ ↦ rfl
  have hF (k : Fin b.particles) (hk : k ∈ F) (s : Fin 2) : E₀ k s = E k s :=
    (hMarkF ⟨k, hk⟩ s x₀).trans (hMarkF ⟨k, hk⟩ s x).symm
  have hD (k : Fin b.particles) (hk : k ∈ F) : dr₀ k = dr k := by
    funext s
    simp only [dr₀, dr, splitArmRecord, dite_eq_left hk, hF k hk s]
    rfl
  have hOld := canonicalSubperiodRouteStatic_of_support b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e i d x₀ (canonicalSubperiodRoute_density_ne_zero b v ht τ σ F
      radius regularity clearance anchorCap visitorCap baseline fill e i d x₀ h₀)
  have hp : openArmPhysicalAnchor b.side p = canonicalSubperiodRouteArmAnchor b τ σ F e i d :=
    localTorusPositionProject_lift b.side _
  have hCount : (C.originalAnchors.filter (C.anchorNeighbor p)).card =
      (C₀.originalAnchors.filter (C₀.anchorNeighbor p₀)).card := by
    congr 1
    ext tag
    simp only [C, C₀, OpenArmDynamicFreezeGeometry.recordedContext, OpenArmDynamicFreezeGeometry.context,
      OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context, Finset.mem_filter]
    refine and_congr_right fun h ↦ ?_
    obtain ⟨tag, _, rfl⟩ := Finset.mem_map.mp h
    rfl
  have hAnchorClose (tag : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles))
      (h : tag ∈ C.originalAnchors) : C.anchorTooClose p tag ↔ C₀.anchorTooClose p₀ tag := by
    obtain ⟨tag, _, rfl⟩ := Finset.mem_map.mp h
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ¬ 6 * radius < torusDistance b.side (openArmPhysicalAnchor b.side p) (E i.val d)
    rw [hp, show E i.val d = x from hMark i d x]
    exact not_lt_of_ge hReach
  · change (C.originalAnchors.filter (C.anchorNeighbor p)).card ≤ anchorCap
    rw [hCount]
    exact hOld.2.1
  · rintro ⟨tag, htag, hc⟩
    exact hOld.2.2.1 ⟨tag, htag, (hAnchorClose tag htag).mp hc⟩
  · change ¬ C.laterArmBad pieces verts j.val.1 j.val.2 (p, E i.val d)
    have hLater : C₀.laterArmBad pieces₀ verts₀ j.val.1 j.val.2 (p, E i.val d) ↔
        C.laterArmBad pieces verts j.val.1 j.val.2 (p, E i.val d) :=
      later_congr D F hA hF hD j.val.1 j.val.2 (p, E i.val d)
    rw [← hLater]
    have hOldLater : ¬ C₀.laterArmBad pieces₀ verts₀ j.val.1 j.val.2 (p₀, E₀ i.val d) := hOld.2.2.2
    rintro (hTooMany | hIrregular | ⟨tag, htag, hClose | hClose⟩)
    · exact hOldLater (Or.inl hTooMany)
    · exact hOldLater (Or.inr (Or.inl hIrregular))
    · exact hOldLater (Or.inr (Or.inr ⟨tag, htag, Or.inl hClose⟩))
    · rcases tag with tag | tag
      · have hPhase := hClose.1.2
        change (1 : Fin 3) = (if tag.2 = 0 then 0 else 2) at hPhase
        split at hPhase <;> norm_num at hPhase
      · have hFrozen := mark_mem_of_mem_visibleVertices D F dr₀ tag htag
        let k : F := ⟨tag.1, hFrozen⟩
        have hDist : torusDistance b.side (E i.val d) (E₀ k.val tag.2) ≤ clearance := hClose.2
        rw [show E i.val d = x from hMark i d x, show E₀ k.val tag.2 = e.1.2 k from hMarkF k tag.2 x₀] at hDist
        exact (not_lt_of_ge hDist) (hAllowed k)

/-- The recorded frozen pins do not depend on the arbitrary fill of the
live endpoints. -/
theorem canonicalSubperiodObservedFrozenPins_change_live (e : Obs) (x₀ x : Torus b.side)
    (hPins : SubperiodObservedFrozenPins D τ σ F (rec (e, x₀))) :
    SubperiodObservedFrozenPins D τ σ F (rec (e, x)) := by
  refine ⟨hPins.assignment, hPins.anchor, fun k ↦ (hPins.mark k).trans ?_⟩
  exact (record_mark_frozen b (t := t) F radius regularity clearance anchorCap visitorCap
    e x₀ ⟨k.val.1, k.property⟩ k.val.2).trans
    (record_mark_frozen b (t := t) F radius regularity clearance anchorCap visitorCap
      e x ⟨k.val.1, k.property⟩ k.val.2).symm

/-- Uniform physical and numerical hypotheses for the observed subperiod
bath, expressed in its actual time, radius and local visitor cap. -/
structure SubperiodRouteBathBounds (b : Box) (v : Interaction)
    (t radius regularity clearance : ℝ) (visitorCap : ℕ)
    (period timeScale c : ℝ) (M : ℝ≥0∞) : Prop where
  timeScale_pos : 0 < timeScale
  duration_le : t ≤ timeScale * radius ^ 2
  radius_pos : 0 < radius
  subperiod : 2 * t < period
  regularity_pos : 0 < regularity
  regularity_le : regularity ≤ 1
  buffer : 2 * regularity ^ (1 / 4 : ℝ) < t
  coarse_drift : 6 * radius * regularity ^ (1 / 4 : ℝ) ≤
    t * (regularity ^ (1 / 16 : ℝ) / 20)
  fine_drift : 6 * radius * regularity ^ (7 / 4 : ℝ) ≤
    t * (regularity ^ (4 / 5 : ℝ) / 2)
  range : confinementRange v ≤ regularity ^ (4 / 5 : ℝ)
  range_radius : confinementRange v ≤ radius
  pin_gap : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance / 2
  bath_room : 10 * radius + subperiodObservedFrozenBound t regularity radius ≤ b.side.val / 2
  pin_room : 4 * radius ≤ b.side.val / 4
  winding : ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side t) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
    1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss t regularity +
      DeletionArmBathGeometry.bathLoss t visitorCap regularity)

set_option maxHeartbeats 1800000 in
/-- Uniformly over the frozen record, both tested arm factors retain
half the free heat near their anchors and off fixed exclusions.
An endpoint with positive paired weight certifies their static tests. -/
theorem exists_uniform_canonicalSubperiodRouteArmHalfFree :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
      ∀ (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
        (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : CanonicalSubperiodLift b), ∀ {period timeScale},
        SubperiodRouteBathBounds b v t radius regularity clearance visitorCap period timeScale c M →
      ∀ (e : SubperiodFrozenMarkExterior b F),
        SubperiodObservedFrozenPins (canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap)
          τ σ F (canonicalSubperiodArmRecord b F (e, 0)) →
      ∀ (i : {i : Fin b.particles // i ∉ F}) (d : Fin 2) (x₀ x : Torus b.side),
        canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline
          fill e i x₀ ≠ 0 →
        x ∈ canonicalSubperiodFixedAllowed b F clearance e →
        torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d) x ≤ 4 * radius →
        canonicalSubperiodArmHeat b t τ σ e.1.1 (canonicalSubperiodRouteArm b F i d).val x *
          (2 : ℝ≥0∞)⁻¹ ≤ canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance anchorCap
            visitorCap baseline fill (canonicalSubperiodRouteArm b F i d) (e, x) := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_deletionSubperiodArmQuality_loss
  refine ⟨c, M, hc, hM, ?_⟩
  intro b v t ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill
    period timeScale hBud e hPins i d x₀ x h₀ hx hNear
  let j := canonicalSubperiodRouteArm b F i d
  let z := canonicalSubperiodArmRecord b F (e, x)
  let data := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
  let pin := canonicalSubperiodRouteArmPin b τ σ F e i d x
  let a := localTorusPositionLift b.side (pin.1 0)
  let q := deletionTerminalArmEnd b.side a (pin.2 0)
  let quality := M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss t regularity
  have hDist : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * radius := hNear
  have hReach : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 6 * radius :=
    hDist.trans (by linarith only [hBud.radius_pos])
  have hEnd : pin.2 0 = data.markPosition z.1 j.val.1 j.val.2 :=
    (record_mark_live b (t := t) F radius regularity clearance anchorCap visitorCap e x i d).symm
  have hStatic := canonicalSubperiodRouteStatic_of_supportedPair b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e i d x₀ x h₀ hReach hx
  have hPins' := canonicalSubperiodObservedFrozenPins_change_live b (t := t) τ σ F
    radius regularity clearance anchorCap visitorCap e 0 x hPins
  have hChord : openArmLiftedNorm (q - a) ≤ 6 * radius := by
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact hReach
  have hLoss := hQuality ht (le_rfl (a := t)) hBud.regularity_pos hBud.regularity_le hBud.radius_pos.le
    hBud.timeScale_pos hBud.duration_le (show t < period by linarith only [ht, hBud.subperiod])
    a q hChord (confinementRange v)
  obtain ⟨shift, hShift, hLift⟩ := exists_subperiodLocalFrozenBath_shift_of_staticTests data τ σ F
    baseline fill z j pin ht hBud.regularity_pos hStatic
  have hGap := subperiodLocalFrozenBath_pinGap_of_staticTests data τ σ F baseline fill z j pin hEnd hPins' hStatic
  obtain ⟨G, hCert⟩ := exists_subperiodLocalArmBathCertificate data v τ σ F baseline fill z j pin ht
    hBud.subperiod hBud.regularity_pos hBud.regularity_le hBud.radius_pos.le hBud.buffer hBud.coarse_drift
    hBud.fine_drift hBud.range hBud.pin_gap hBud.bath_room shift hShift hLift (fun k s ↦ (hGap k s).le)
    hStatic (qualityLoss := quality) hLoss
  let H := subperiodLocalFrozenBath F t e.2 j (pin.1 0) radius
  let K := MarkedSegment.SubperiodFragment.BathInterval (Equiv.refl Bool) false true
    (fun _ : H ↦ .terminal) (fun _ ↦ true)
  have hPart := canonicalSubperiodRecordedArmDensity_halfFree_le_of_localCertificate b v ht τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill j (e, x) (I := K) (T := t) (period := period)
    (C := visitorCap) (gap := clearance / 2) (frozenBound := subperiodObservedFrozenBound t regularity radius)
    (allowed := {x}) (qualityLoss := quality)
    (fraction := 1 - (quality + DeletionArmBathGeometry.bathLoss t visitorCap regularity))
  dsimp only at hPart
  rw [show j = canonicalSubperiodRouteArm b F i d from rfl, canonicalSubperiodRouteArmPin_eq b τ σ F e i d x] at hPart
  exact hPart G hCert (mem_singleton x) hDist hBud.range_radius hBud.pin_room le_rfl hBud.winding

set_option maxHeartbeats 1400000 in
theorem exists_canonicalSubperiodRouteArmHalfFree :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
      ∀ {period timeScale}, SubperiodRouteBathBounds b v t radius regularity clearance visitorCap period timeScale c M →
      ∀ (e : Obs), SubperiodObservedFrozenPins D τ σ F (rec (e, 0)) →
      ∀ (i : Live) (d : Fin 2) (x₀ x : Torus b.side), paired e i x₀ ≠ 0 →
        x ∈ canonicalSubperiodFixedAllowed b F clearance e →
        torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d) x ≤ 4 * radius →
        canonicalSubperiodArmHeat b t τ σ e.1.1 (canonicalSubperiodRouteArm b F i d).val x *
          (2 : ℝ≥0∞)⁻¹ ≤ density (canonicalSubperiodRouteArm b F i d) (e, x) := by
  obtain ⟨c, M, hc, hM, h⟩ := exists_uniform_canonicalSubperiodRouteArmHalfFree
  exact ⟨c, M, hc, hM, h b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill⟩
end
end BoseEinstein


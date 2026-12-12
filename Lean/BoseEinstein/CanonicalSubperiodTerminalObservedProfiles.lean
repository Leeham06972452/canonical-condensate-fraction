import BoseEinstein.CanonicalSubperiodTerminalEndpointScales
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw

/-! # The tagged endpoint profiles use the canonical observed bath -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

open private canonicalSubperiodRecordedArmDensity_eq_split_tested
  from BoseEinstein.OpenArmCanonicalSubperiodArmRelink
open private paired_ne_zero_of_physicalEndpointBase
  from BoseEinstein.DeletionTransportSubperiodRouteCaps
open private terminalLiftKernel_le_taggedPinned from BoseEinstein.CanonicalSubperiodTerminalProfileBath
open private canonicalSubperiodRouteArmPin_eq from BoseEinstein.DeletionTransportSubperiodRouteArmBounds
open private record_mark_live from BoseEinstein.DeletionTransportSubperiodRouteCaps

variable {b : Box} (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "W" => subperiodTerminalAssignmentWeight v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "K" => subperiodTerminalPairKernel v hr radius regularity clearance
  anchorCap visitorCap baseline fill

variable (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t)

local notation "F" => SubperiodRemainderTag.frozen t
local notation "root" => Sigma.fst t
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "i₀" => (Subtype.mk root t.root_not_mem_frozen : Live)
local notation "regroup" => splitCanonicalSubperiodRootBath b root F t.root_not_mem_frozen
local notation "fibre" => splitSubperiodSplitFrozenMarks b root F t.root_not_mem_frozen
local notation "record" => canonicalSubperiodArmRecord b F
local notation "closed" => splitCanonicalSubperiodFrozenMarks b F

private theorem terminalClosedRecord_eq (x : X) :
    closed (subperiodDiagonalClosedRecord b root x (subperiodTerminalSplitRecord t p).1,
      (subperiodTerminalSplitRecord t p).2) = (regroup).symm (p, x) := by
  apply (regroup).injective
  rw [(regroup).apply_symm_apply, splitCanonicalSubperiodRootBath_diagonal]
  congr 1
  exact (fibre).apply_symm_apply p

private theorem terminalClosedRecord_fst (x : X) : ((regroup).symm (p, x)).1 = p.1 := rfl

private theorem terminalClosedRecord_mark (x : X) : ((regroup).symm (p, x)).2 i₀ = x := by
  have h := congrArg Prod.snd ((regroup).apply_symm_apply (p, x))
  exact h

variable (a : SubperiodTerminalAssignment t)

local notation "τ" => Subtype.val (Prod.fst a)
local notation "σ" => Subtype.val (Prod.snd a)
local notation "closedK" => canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1200000 in
/-- The kernel of either arm of the tagged root is exactly the one used
in the closed observed bath theorem, with the same frozen exterior. -/
theorem subperiodTerminalPairKernel_eq_closed (d : Fin 2) (x : X) :
    K t p a d x = closedK (canonicalSubperiodRouteArm b F i₀ d) (p.1, x) := by
  let z := subperiodTerminalSplitRecord t p
  let j := subperiodSplitRootArm t.root_not_mem_frozen d
  have hm := canonicalSubperiodRecordedArmDensity_eq_split_tested b v hr F radius regularity clearance
    anchorCap visitorCap baseline fill root t.root_not_mem_frozen τ σ x z j
  dsimp only at hm
  rw [terminalClosedRecord_eq t p x, terminalClosedRecord_fst t p x,
    show canonicalSubperiodRemainingPair b F j = i₀ from rfl, terminalClosedRecord_mark t p x] at hm
  rw [show canonicalSubperiodRouteArm b F i₀ d = j from rfl, hm]
  unfold subperiodTerminalPairKernel subperiodSplitObservedArmFactor
  have hHalf : subperiodHalfAt (x, x) d = x := by fin_cases d <;> rfl
  change subperiodSplitArmFreeHeat b root (r := r) τ σ z.1 j.val
    (subperiodSplitMarkPosition b root x x z.1 root d) * _ = _
  rw [subperiodSplitMarkPosition_root, hHalf]
  rfl

set_option maxHeartbeats 1200000 in
/-- One positive tagged root weight gives a completion of the closed
frozen record with a positive paired factor at every unfrozen mark. -/
theorem subperiodTerminalClosedPairs_ne_zero_of_weight_ne_zero (q : ℝ) {x : X}
    (hx : W t p a q x ≠ 0) (i : Live) :
    paired p.1 i (((regroup).symm (p, x)).2 i) ≠ 0 := by
  let z := subperiodTerminalSplitRecord t p
  have hBase : subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill t.root_not_mem_frozen x x z ≠ 0 := by
    intro h
    apply hx
    unfold subperiodTerminalAssignmentWeight subperiodSplitPositiveBranchWeight
    rw [show subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance anchorCap
      visitorCap baseline fill t.root_not_mem_frozen x x z = 0 from h, zero_mul]
  rw [subperiodSplitPositiveBranchBase_diagonal_eq_closed, terminalClosedRecord_eq t p x] at hBase
  have hPair := paired_ne_zero_of_physicalEndpointBase b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill ((regroup).symm (p, x)).1 ((regroup).symm (p, x)).2 hBase i
  rwa [terminalClosedRecord_fst t p x] at hPair

local notation "Bath" => {j : Fin b.particles // j ≠ root}
local notation "center" => subperiodTerminalBathCenter t p
local notation "first" => subperiodTerminalPairAnchor t p a 0

private theorem terminalClosedRecord_bath (x : X) (j : Bath) :
    (if hj : j.val ∈ F then p.1.1.2 ⟨j.val, hj⟩ else ((regroup).symm (p, x)).2 ⟨j.val, hj⟩) = center j := by
  let z := subperiodTerminalSplitRecord t p
  let q := subperiodDiagonalClosedRecord b root x z.1
  have h := congrArg (fun c : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b) ↦ c.1.1.2 j.val)
    ((closed).symm_apply_apply (q, z.2))
  change ((closed).symm (closed (q, z.2))).1.1.2 j.val = q.1.2 j.val at h
  rw [show closed (q, z.2) = (regroup).symm (p, x) from terminalClosedRecord_eq t p x] at h
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ X) (fun j ↦ j ∈ F)).symm
    ((((regroup).symm (p, x)).1.1).2, ((regroup).symm (p, x)).2) j.val = q.1.2 j.val at h
  rw [terminalClosedRecord_fst t p x] at h
  have hCenter : q.1.2 j.val = center j := mergeRootConfiguration_bath b root x z.1.1.2 j
  rw [hCenter] at h
  simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply] using h

set_option maxHeartbeats 1400000 in
/-- The checked closed visitor and anchor caps count all fixed centers
visible to a positive tagged root assignment. -/
theorem subperiodTerminalBathCenter_count_le (q R : ℝ) {x : X}
    (hx : W t p a q x ≠ 0) (hR : R ≤ radius) (hRadius : 0 < radius)
    (hPins : SubperiodObservedFrozenPins D τ σ F (record (p.1, 0))) :
    (Finset.univ.filter fun j ↦ torusDistance b.side first (center j) ≤ 7 * R).card ≤ visitorCap + anchorCap := by
  let u := ((regroup).symm (p, x)).2
  let j (k : Bath) : F ⊕ Live := if hk : k.val ∈ F then .inl ⟨k.val, hk⟩ else .inr ⟨k.val, hk⟩
  let val : F ⊕ Live → Fin b.particles := Sum.elim Subtype.val Subtype.val
  let H := (Finset.univ : Finset (F ⊕ Live)).filter (fun k ↦
    torusDistance b.side first (Sum.elim (fun k : F ↦ p.1.1.2 k) u k) ≤ 7 * radius)
  have hCap : H.card ≤ visitorCap + anchorCap := card_canonicalSubperiodRouteCenters_le b v hr τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill p.1
    (canonicalSubperiodFrozenIncomingPins_of_observed b τ σ F radius regularity clearance anchorCap visitorCap
      p.1 0 hPins) u (subperiodTerminalClosedPairs_ne_zero_of_weight_ne_zero v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t p a q hx) i₀ hRadius
  refine (Finset.card_le_card_of_injOn j (t := H) ?_ ?_).trans hCap
  · intro k hk
    have hCenter := terminalClosedRecord_bath t p x k
    have he : Sum.elim (fun k : F ↦ p.1.1.2 k) u (j k) = center k := by
      by_cases hkF : k.val ∈ F
      · rw [dite_eq_left hkF] at hCenter
        simpa only [j, dite_eq_left hkF, Sum.elim_inl] using hCenter
      · rw [dite_eq_right hkF] at hCenter
        simpa only [j, u, dite_eq_right hkF, Sum.elim_inr] using hCenter
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he]
    exact (Finset.mem_filter.mp hk).2.trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  · have hj (k : Bath) : val (j k) = k.val := by
      by_cases hk : k.val ∈ F <;> simp [j, val, hk]
    intro k _ k' _ h
    exact Subtype.ext ((hj k).symm.trans ((congrArg val h).trans (hj k')))

private theorem subperiodTerminal_mem_canonicalSubperiodFixedAllowed (B : Finset Bath) (x : X)
    (hB : ∀ (j : F), (⟨j.val, fun h ↦ t.root_not_mem_frozen (h ▸ j.property)⟩ : Bath) ∈ B)
    (hx : x ∈ deletionRetainedFixedAllowed b.side B center clearance) :
    x ∈ canonicalSubperiodFixedAllowed b F clearance p.1 := by
  intro j
  let k : Bath := ⟨j.val, fun h ↦ t.root_not_mem_frozen (h ▸ j.property)⟩
  have hCenter : center k = p.1.1.2 j := by
    simpa [k, j.property] using (terminalClosedRecord_bath t p x k).symm
  by_contra! h
  rw [← hCenter] at h
  apply hx
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hB j, by
    change torusDistance b.side (center k) x ≤ clearance
    rwa [torusDistance_comm]⟩⟩

set_option maxHeartbeats 1400000 in
/-- The tagged arm factors retain half their free heat near an active
root's anchors whenever all frozen marks are excluded. Both the complete
profile exclusion and the fixed-only unary exclusion do this. -/
theorem exists_uniform_subperiodTerminalPairKernel_halfFree :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
      ∀ (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : SubperiodSplitArm b) {period timeScale : ℝ},
        SubperiodRouteBathBounds b v r radius regularity clearance visitorCap period timeScale c M →
        ∀ (t : SubperiodRemainderTag b) (p : SubperiodRemainderFibre b t) (a : SubperiodTerminalAssignment t),
        SubperiodObservedFrozenPins (canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap)
          a.1.val a.2.val t.frozen (canonicalSubperiodArmRecord b t.frozen (p.1, 0)) →
        ∀ (q : ℝ) (x₀ : Torus b.side),
        subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap baseline fill
          t p a q x₀ ≠ 0 →
        let QBath := {j : Fin b.particles // j ≠ t.1}
        ∀ (B : Finset QBath),
        (∀ (j : t.frozen), (⟨j.val, fun h ↦ t.root_not_mem_frozen (h ▸ j.property)⟩ : QBath) ∈ B) →
        ∀ (i : Fin 2) (x : Torus b.side),
        x ∈ deletionRetainedFixedAllowed b.side B (subperiodTerminalBathCenter t p) clearance →
        torusDistance b.side (subperiodTerminalPairAnchor t p a i) x ≤ 4 * radius →
        freeTorusHeatKernel b.side r (subperiodTerminalPairAnchor t p a i) x * (2 : ℝ≥0∞)⁻¹ ≤
          subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill t p a i x := by
  obtain ⟨c, M, hc, hM, hHalf⟩ := exists_uniform_canonicalSubperiodRouteArmHalfFree
  refine ⟨c, M, hc, hM, ?_⟩
  intro b v l r hr radius regularity clearance anchorCap visitorCap baseline fill period timeScale hBath t p a hPins
    q x₀ hx₀ QBath B hB i x hx hReach
  have hPair := subperiodTerminalClosedPairs_ne_zero_of_weight_ne_zero v l hr radius regularity clearance anchorCap
    visitorCap baseline fill t p a q hx₀ ⟨t.1, t.root_not_mem_frozen⟩
  rw [terminalClosedRecord_mark t p x₀] at hPair
  have hAllowed := subperiodTerminal_mem_canonicalSubperiodFixedAllowed clearance t p B x hB hx
  have hX := hHalf b v hr a.1.val a.2.val t.frozen radius regularity clearance anchorCap visitorCap baseline fill
    hBath p.1 hPins ⟨t.1, t.root_not_mem_frozen⟩ i x₀ x hPair hAllowed hReach
  rwa [← subperiodTerminalPairKernel_eq_closed v hr radius regularity clearance anchorCap visitorCap baseline fill
    t p a i x] at hX

set_option maxHeartbeats 1700000 in
private theorem terminalClosedRoot_directLower
    (d : Fin 2) (x₀ x : X) (h₀ : paired p.1 i₀ x₀ ≠ 0)
    (hPins : SubperiodObservedFrozenPins D τ σ F (record (p.1, 0)))
    (hx : x ∈ canonicalSubperiodFixedAllowed b F clearance p.1)
    (hNear : torusDistance b.side (subperiodTerminalPairAnchor t p a d) x ≤ 4 * radius)
    {period timeScale c fraction : ℝ} {M : ℝ≥0∞}
    (hBath : SubperiodRouteBathBounds b v r radius regularity clearance visitorCap period timeScale c M)
    (hQuality : ∀ {t T u r b period : ℝ}, 0 < t → t ≤ T → 0 < u → u ≤ 1 → 0 ≤ r → 0 < b →
      t ≤ b * r ^ 2 → t < period → ∀ a x : Point, openArmLiftedNorm (x - a) ≤ 6 * r → ∀ A : ℝ,
        Bridge.law (deletionArmGood t period a x r u A)ᶜ ≤
          M * ENNReal.ofReal (Real.exp (-c / b)) + deletionArmMeshLoss T u)
    (hBudget : ENNReal.ofReal fraction ≤ 1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) +
      deletionArmMeshLoss r regularity + DeletionArmBathGeometry.bathLoss r visitorCap regularity)) :
    ENNReal.ofReal fraction * deletionArmDirectGaussian r
      (torusLocalPosition b.side (subperiodTerminalPairAnchor t p a d) x) ≤ K t p a d x := by
  let j := canonicalSubperiodRouteArm b F i₀ d
  let z := record (p.1, x)
  let pin := canonicalSubperiodRouteArmPin b τ σ F p.1 i₀ d x
  let A := localTorusPositionLift b.side (pin.1 0)
  let y := deletionTerminalArmEnd b.side A (pin.2 0)
  let quality := M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss r regularity
  have hAnchor : pin.1 0 = subperiodTerminalPairAnchor t p a d := rfl
  have hEnd : pin.2 0 = (D).markPosition z.1 j.val.1 j.val.2 :=
    (record_mark_live b (t := r) F radius regularity clearance anchorCap visitorCap p.1 x i₀ d).symm
  have hDist : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * radius := hNear
  have hReach : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 6 * radius :=
    hDist.trans (by linarith only [hBath.radius_pos])
  have hStatic := canonicalSubperiodRouteStatic_of_supportedPair b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill p.1 i₀ d x₀ x h₀ hReach hx
  have hPins' := canonicalSubperiodObservedFrozenPins_change_live b (t := r) τ σ F radius regularity clearance
    anchorCap visitorCap p.1 0 x hPins
  have hChord : openArmLiftedNorm (y - A) ≤ 6 * radius := by
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact hReach
  have hLoss := hQuality hr (le_rfl (a := r)) hBath.regularity_pos hBath.regularity_le hBath.radius_pos.le
    hBath.timeScale_pos hBath.duration_le (show r < period by linarith only [hr, hBath.subperiod])
    A y hChord (confinementRange v)
  obtain ⟨shift, hShift, hLift⟩ := exists_subperiodLocalFrozenBath_shift_of_staticTests D τ σ F
    baseline fill z j pin hr hBath.regularity_pos hStatic
  have hGap := subperiodLocalFrozenBath_pinGap_of_staticTests D τ σ F baseline fill z j pin hEnd hPins' hStatic
  obtain ⟨G, hCert⟩ := exists_subperiodLocalArmBathCertificate D v τ σ F baseline fill z j pin hr
    hBath.subperiod hBath.regularity_pos hBath.regularity_le hBath.radius_pos.le hBath.buffer hBath.coarse_drift
    hBath.fine_drift hBath.range hBath.pin_gap hBath.bath_room shift hShift hLift (fun k s ↦ (hGap k s).le)
    hStatic (qualityLoss := quality) hLoss
  let tag := subperiodCanonicalAnchorTag τ σ j.val
  let w (s : CanonicalSubperiodLift b) := canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j ((p.1, x), s)
  have hw : Measurable w := (measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill j).comp measurable_prodMk_left
  have hTest := hCert.lift_test_and_factor hDist hBath.range_radius
  have hCompare := terminalLiftKernel_le_taggedPinned tag b.side v hr pin hw G
    (fun _ ↦ subperiodDiagonalPhase r) r period radius regularity (by
      intro β hβ
      have h := hTest β hβ
      let S : Set ((SubperiodFrozenMarkExterior b F × X) × CanonicalSubperiodLift b) :=
        {q | q.2 ∈ ((D).dynamicGeometry baseline).allowedArms Finset.univ F (D).markPosition fill (record q.1) j}
      change _ ≤ S.indicator _ ((p.1, x), tag, A, y, β)
      rw [indicator_of_mem (show ((p.1, x), tag, A, y, β) ∈ S from h.1)]
      exact h.2.le)
  have hControl : torusDistance b.side (deletionTerminalArmAnchor b.side A) (pin.2 0) ≤ 4 * radius := by
    rwa [show deletionTerminalArmAnchor b.side A = pin.1 0 from localTorusPositionProject_lift b.side _]
  have hLow := (hCert.control.liftKernel_bounds (mem_singleton (pin.2 0)) hControl hBudget).1
  have hProj : deletionTerminalArmAnchor b.side A = subperiodTerminalPairAnchor t p a d :=
    (localTorusPositionProject_lift b.side _).trans hAnchor
  have hKernel : canonicalSubperiodRecordedArmKernel b hr τ σ F j (p.1, x) =
      openArmTaggedLiftedPinnedKernel tag b.side hr pin := by
    unfold canonicalSubperiodRecordedArmKernel canonicalSubperiodLiftKernel
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact congrArg _ (canonicalSubperiodRouteArmPin_eq b τ σ F p.1 i₀ d x)
  rw [subperiodTerminalPairKernel_eq_closed v hr radius regularity clearance anchorCap visitorCap baseline fill]
  change ENNReal.ofReal fraction * deletionArmDirectGaussian r
      (torusLocalPosition b.side (subperiodTerminalPairAnchor t p a d) x) ≤
    freeTorusHeatKernel b.side r (pin.1 0) (pin.2 0) * (∫⁻ s, w s ∂canonicalSubperiodRecordedArmKernel b hr τ σ F j (p.1, x))
  rw [hKernel]
  have hLow' : ENNReal.ofReal fraction * deletionArmDirectGaussian r
      (torusLocalPosition b.side (deletionTerminalArmAnchor b.side A) x) ≤
      deletionTerminalArmLiftKernel G b.side v (fun _ ↦ subperiodDiagonalPhase r) r r period radius regularity A x := hLow
  rw [hProj] at hLow'
  exact hLow'.trans hCompare

omit p a in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The actual canonical remainder reference supplies the frozen pins
for every assignment of the free anchors in its tag. -/
theorem canonicalSubperiodRemainderReference_observedPins_ae (T : Temperature) (hl : 0 < l) :
    ∀ᵐ z : Ω ∂canonicalSubperiodRemainderReference b l hr v T, ∀ a : SubperiodTerminalAssignment z.1,
      SubperiodObservedFrozenPins D a.1.val a.2.val z.1.frozen (canonicalSubperiodArmRecord b z.1.frozen (z.2.1, 0)) := by
  unfold canonicalSubperiodRemainderReference
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro t _
  rw [(measurableEmbedding_deletionSigmaMk t).ae_map_iff]
  let μ := canonicalSubperiodFrozenMarkPrior b l hr t.leftAssignment t.rightAssignment t.frozen
  have hν := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure μ := by unfold μ canonicalSubperiodFrozenMarkPrior; infer_instance
  show ∀ᵐ p ∂μ.prod (volume : Measure (UnfrozenBathPositions b t.1 t.frozen)),
    ∀ a : SubperiodTerminalAssignment t, SubperiodObservedFrozenPins D a.1.val a.2.val t.frozen
      (canonicalSubperiodArmRecord b t.frozen (p.1, 0))
  rw [ae_all_iff]
  intro a
  have hRelink : ∀ d i, i ∈ t.frozen → (subperiodCanonicalAssignment t.leftAssignment t.rightAssignment d).symm i =
      (subperiodCanonicalAssignment a.1.val a.2.val d).symm i := by
    intro d i hi
    have hi' := subset_subperiodSplitRecordedMarkSet b t.frozen t.selection hi
    fin_cases d
    · exact (a.1.property i hi').symm
    · exact (a.2.property i hi').symm
  have hPrior := canonicalSubperiodFrozenMarkPrior_relink b t.leftAssignment t.rightAssignment a.1.val a.2.val
    t.frozen hRelink l hr
  have hPins := canonicalSubperiodRouteObservedPins_ae b hr a.1.val a.2.val t.frozen radius regularity clearance
    anchorCap visitorCap hl
  rw [← hPrior] at hPins
  exact (Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (volume : Measure (UnfrozenBathPositions b t.1 t.frozen)))).ae hPins

set_option maxHeartbeats 2300000 in
/-- The canonical frozen reference and tested arm weights supply both
endpoint bounds with box-independent heat constants. The profile uses
the full retained fraction from the loss budget, which can tend to one.
Only the numerical scale and volume budgets remain as inputs. -/
theorem exists_uniform_canonicalSubperiodTerminalEndpointBounds_of_observedBath :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞), 0 < c₀ ∧ M₀ < ∞ ∧
      ∀ {a₀ b₀ : ℝ}, 0 < a₀ → 0 < b₀ → ∃ G : ℝ, 0 < G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : SubperiodSplitArm b) {period timeScale : ℝ},
        SubperiodRouteBathBounds b v r radius regularity clearance visitorCap period timeScale c₀ M₀ →
        (0 < l) → l + r = T.val⁻¹ / 2 → 0 < interactionPartitionFunction b v T →
        ∀ {ε q : ℝ}, 0 < ε → 0 < q → q ≤ 1 / 2 → ε ≤ q ^ (4 * (anchorCap + 1)) →
        2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 →
        (∀ (left right : Equiv.Perm (Fin b.particles)) (frozen : Finset (Fin b.particles)) (i : Fin b.particles)
          (hF : i ∉ frozen) (x : Torus b.side), SubperiodSplitDeficitBoundAE b i v l hr left right frozen hF radius
            regularity clearance anchorCap visitorCap baseline fill ε x x) →
        ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n),
        ∀ {w t₀ α fraction densityCap reachCap : ℝ}, 0 ≤ w → w < 1 / 2 → 0 < t₀ → 0 < α →
        1 / 2 ≤ fraction → ENNReal.ofReal fraction ≤ 1 - (M₀ * ENNReal.ofReal (Real.exp (-c₀ / timeScale)) +
          deletionArmMeshLoss r regularity + DeletionArmBathGeometry.bathLoss r visitorCap regularity) →
        let R := torusMeshWidth b.side m
        let Q := torusTerminalCube b.side site w sub
        let excluded := ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)
        let δ := excluded / (volume : Measure (Torus b.side)).real Q
        let profileCost := deletionTerminalPairFactor t₀ (fun _ ↦ deletionTerminalWindingRemainder b.side r) (fun _ ↦ fraction) δ
        let error := (G / R ^ 3) * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3))
        0 ≤ clearance → clearance ≤ R → R ≤ radius → t₀ * R ^ 2 ≤ r →
        a₀ * R ^ 2 ≤ r → r ≤ b₀ * R ^ 2 → r ≤ b.side.val ^ 2 →
        2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R → δ < 1 →
        excluded ≤ R ^ 3 / 2 → error < 1 → (b.particles : ℝ) / b.side.val ^ 3 ≤ densityCap →
        6 * radius + R ≤ reachCap →
        CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap visitorCap
          baseline fill site Q q α profileCost error
          (error / (α * (volume : Measure (Torus b.side)).real Q) * (densityCap * (4 * Real.pi * reachCap ^ 3))) := by
  obtain ⟨c₀, M₀, hc₀, hM₀, hQuality⟩ := exists_deletionSubperiodArmQuality_loss
  refine ⟨c₀, M₀, hc₀, hM₀, ?_⟩
  intro a₀ b₀ ha₀ hb₀
  obtain ⟨c, C, hc, hC, hArmScale⟩ := exists_deletionArmKernel_scale_bounds ha₀ hb₀
    (show 0 < (1 / 2 : ℝ) by norm_num)
  let G := 2 * C ^ 2 / c ^ 2
  refine ⟨G, by dsimp only [G]; positivity, ?_⟩
  intro b v T l r hr radius regularity clearance anchorCap visitorCap baseline fill period timeScale hBath
    hl ht hZ ε q hε hq hq₁ hCutoff hqSmall hMean m n hm hn site sub w t₀ α fraction densityCap reachCap
    hw₀ hw ht₀ hα hFraction hBudget R Q excluded δ profileCost error hs hsr hRadius hTime hScaleLo hScaleHi hSide
    hWidth hδ hHomeVol hSmall hDensity hReach
  have hR : 0 < R := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hVol : 0 < (volume : Measure (Torus b.side)).real Q := by
    rw [measureReal_def, volume_torusTerminalCube b.side hm hn site sub hw₀ hw.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hw).le _)]
    exact pow_pos (torusTerminalCubeWidth_pos b.side hm hn hw) 3
  have hError : 0 ≤ error := by dsimp only [error, G]; positivity
  have hRoom := (mul_le_mul_of_nonneg_left hRadius (by norm_num : (0 : ℝ) ≤ 4)).trans hBath.pin_room
  have hPinned := canonicalSubperiodRemainderReference_observedPins_ae (b := b) v l hr radius regularity clearance anchorCap
    visitorCap T hl
  have hDirect (z : SubperiodRemainder b) (a : SubperiodTerminalAssignment z.1)
      (hPins : SubperiodObservedFrozenPins (canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap)
        a.1.val a.2.val z.1.frozen (canonicalSubperiodArmRecord b z.1.frozen (z.2.1, 0)))
      {x₀ : Torus b.side} (hx₀ : subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap
        visitorCap baseline fill z.1 z.2 a q x₀ ≠ 0)
      {B : Finset {j : Fin b.particles // j ≠ z.1.1}}
      (hB : ∀ (j : z.1.frozen), (⟨j.val, fun h ↦ z.1.root_not_mem_frozen (h ▸ j.property)⟩ : {j : Fin b.particles // j ≠ z.1.1}) ∈ B)
      (i : Fin 2) (x : Torus b.side) (hx : x ∈ deletionRetainedFixedAllowed b.side B
        (subperiodTerminalBathCenter z.1 z.2) clearance)
      (hNear : torusDistance b.side (subperiodTerminalPairAnchor z.1 z.2 a i) x ≤ 4 * R) :
      ENNReal.ofReal fraction * deletionArmDirectGaussian r (torusLocalPosition b.side
        (subperiodTerminalPairAnchor z.1 z.2 a i) x) ≤ subperiodTerminalPairKernel v hr radius regularity clearance
          anchorCap visitorCap baseline fill z.1 z.2 a i x := by
    have hPair := subperiodTerminalClosedPairs_ne_zero_of_weight_ne_zero v l hr radius regularity clearance anchorCap
      visitorCap baseline fill z.1 z.2 a q hx₀ ⟨z.1.1, z.1.root_not_mem_frozen⟩
    rw [terminalClosedRecord_mark z.1 z.2 x₀] at hPair
    exact terminalClosedRoot_directLower v hr radius regularity clearance anchorCap visitorCap baseline fill z.1 z.2 a
      i x₀ x hPair hPins (subperiodTerminal_mem_canonicalSubperiodFixedAllowed clearance z.1 z.2 B x hB hx)
      (hNear.trans (mul_le_mul_of_nonneg_left hRadius (by norm_num))) hBath hQuality hBudget
  apply canonicalSubperiodTerminalEndpointBounds_of_homeMass b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hBath.range_radius hBath.radius_pos.le hε hq hq₁ hCutoff hqSmall
    hm site hMean Q hα hVol hError hDensity hReach
  · filter_upwards [hPinned] with z hz
    apply canonicalSubperiodTerminalSiteProfile_le_mean_of_activeDirectBounds v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hm hn site sub hw₀ hw hs ht₀ (fun _ ↦ fraction)
      (fun _ ↦ lt_of_lt_of_le (by norm_num) hFraction) q z hsr hTime hRoom hWidth hδ
    · intro a _ ⟨x₀, _, hx₀⟩
      exact subperiodTerminalBathCenter_count_le v l hr radius regularity clearance anchorCap visitorCap baseline
        fill z.1 z.2 a q R (x := x₀) (fun h ↦ hx₀ (by rw [h, ENNReal.toReal_zero]))
        hRadius hBath.radius_pos (hz a)
    · intro a ha ⟨x₀, _, hx₀⟩ i x hx hxA
      have hSite := (mem_subperiodTerminalSiteRetention site z.1 z.2 a).mp ha
      have hNear := terminalCube_retainedAnchors_distance_le b.side hm hn site sub hw₀ hw.le
        (subperiodTerminalPairAnchor z.1 z.2 a) hSite.1 hSite.2 i x hx
      exact hDirect z a (hz a) (x₀ := x₀) (fun h ↦ hx₀ (by rw [h, ENNReal.toReal_zero]))
        (fun _ ↦ Finset.mem_univ _) i x hxA hNear
  · filter_upwards [hPinned] with z hz
    intro a ha hSection
    let B := Finset.univ \ subperiodTerminalOtherRetained z.1 z.2 a R
    let A := deletionRetainedFixedAllowed b.side B (subperiodTerminalBathCenter z.1 z.2) clearance
    let anchor := subperiodTerminalPairAnchor z.1 z.2 a
    let kernel := subperiodTerminalPairKernel v hr radius regularity clearance anchorCap visitorCap baseline fill z.1 z.2 a
    obtain ⟨x₀, hx₀⟩ : ∃ x, subperiodTerminalAssignmentWeight v l hr radius regularity clearance anchorCap visitorCap
        baseline fill z.1 z.2 a q x ≠ 0 := by
      by_contra! h
      simp [h] at hSection
    have hCount := subperiodTerminalBathCenter_count_le v l hr radius regularity clearance anchorCap visitorCap
      baseline fill z.1 z.2 a q R hx₀ hRadius hBath.radius_pos (hz a)
    have hCountB : (B.filter fun j ↦ torusDistance b.side (anchor 0) (subperiodTerminalBathCenter z.1 z.2 j) ≤ 7 * R).card
        ≤ visitorCap + anchorCap := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans hCount
    have hB (j : z.1.frozen) : (⟨j.val, fun h ↦ z.1.root_not_mem_frozen (h ▸ j.property)⟩ :
        {j : Fin b.particles // j ≠ z.1.1}) ∈ B := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, fun hj ↦ ?_⟩
      exact (Finset.mem_filter.mp hj).2.1 (subset_subperiodSplitRecordedMarkSet b z.1.frozen z.1.selection j.property)
    have hBounds (i : Fin 2) := hArmScale b.side hR hScaleLo hScaleHi hSide (anchor i) A (kernel i)
      (subperiodTerminalPairKernel_le_free v hr radius regularity clearance anchorCap visitorCap baseline fill z.1 z.2 a i)
      (fun x hx hNear ↦ by
        let y := torusLocalPosition b.side (anchor i) x
        refine ⟨y, ?_, (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hFraction) bot_le).trans
          (hDirect z a (hz a) hx₀ hB i x hx hNear)⟩
        change (∑ j, y j ^ 2) ≤ torusDistance b.side (anchor i) x ^ 2
        rw [← norm_torusLocalPosition, show torusLocalPosition b.side (anchor i) x = y from rfl,
          PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp only [Real.norm_eq_abs, sq_abs, le_refl])
    have hSite := (mem_subperiodTerminalSiteRetention site z.1 z.2 a).mp ha
    have hHeight := (subperiodTerminalRetainedUnary_height_of_homeBounds v hr radius regularity clearance
      anchorCap visitorCap baseline fill z.1 z.2 a hm site hSite hs hc hC hsr hCountB hHomeVol
      (fun i ↦ (hBounds i).1) (fun i x hx hxA ↦ by
        have hNear := retainedAnchors_distance_le_of_mem_home_or_face b.side hm hSite.1 hx (Or.inl rfl) hSite.2
        fin_cases i
        · exact (hBounds 0).2 x hxA hNear.1
        · exact (hBounds 1).2 x hxA hNear.2)).2
    exact subperiodTerminalActualCellProbability_sub_unary_le v l hr radius regularity clearance anchorCap
      visitorCap baseline fill z.1 z.2 a q R Q hs (hsr.trans hRadius)
      (subperiodTerminalRetainedUnaryRaw_reach_of_ne_zero v hr radius regularity clearance anchorCap visitorCap
        baseline fill z.1 z.2 a R)
      (integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance anchorCap visitorCap
        baseline fill z.1 a z.2 R) hSection (show 0 ≤ G / R ^ 3 by dsimp only [G]; positivity) (ae_of_all _ hHeight)
      (subperiodTerminalNearbyRetained_card_le_of_weight_ne_zero v l hr radius regularity clearance anchorCap
        visitorCap baseline fill z.1 z.2 a q R hx₀ hBath.radius_pos.le) hSmall

end
end BoseEinstein

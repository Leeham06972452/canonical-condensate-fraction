import BoseEinstein.DeletionTransportSubperiodLocalBath

/-! # Exact torus bath weight on the recorded local bath -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

/-- Every recorded same-half bath comparison has the same elapsed-time
clock, written in the anchor-to-mark orientation of both arms. -/
def subperiodDiagonalPhase (t : ℝ) : Measure (Time × Time) :=
  ENNReal.ofReal t • (volume : Measure Time).map (fun s ↦ (s, s))

set_option maxHeartbeats 1200000 in
/-- The computed torus bath on the recorded visitor list is exactly the
actual two-half weight of a confined individual lift. -/
theorem canonicalSubperiodLiftedFactors_eq_localTorusBath {b : Box} {J : Type*} [Fintype J]
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (t : ℝ) (v : Interaction) (j : RemainingArm F) (z : FrozenArm F → CanonicalSubperiodLift b)
    (a x : Point) {radius : ℝ} (hRadius : 0 < radius) (hRange : confinementRange v ≤ radius)
    (T u : ℝ) (good : Set Bridge.Noise) (β : Bridge.Noise) (hβ : β ∈ good) :
    let anchor := deletionTerminalArmAnchor b.side a
    let H := subperiodLocalFrozenBath F t z j anchor radius
    let read := deletionArmProjectedLift b.side t a x true β
    read ∈ deletionArmConfined b.side anchor (10 * radius) →
    ∀ (G : DeletionArmBathGeometry H J),
    (∀ (i : H) s, openArmPinnedSamplePath b.side t (z i).2 s 0 = deletionTerminalArmAnchor b.side (G.lift i s)) →
    (∀ i s q, G.overlap i s q ↔ s = q) →
    let s : CanonicalSubperiodLift b := (subperiodCanonicalAnchorTag τ σ j.val, a, x, β)
    (G.mesh T u).torusWeight b.side v (fun _ ↦ subperiodDiagonalPhase t) (fun ω q ↦ leg t a x ω q) G.lift good β =
      canonicalSubperiodLiftedFactor b v t τ σ F 0 (.inr (.inl j)) z (fun _ ↦ s) *
      canonicalSubperiodLiftedFactor b v t τ σ F 1 (.inr (.inl j)) z (fun _ ↦ s) := by
  intro anchor H read hConf G hFrozen hDiagonal s
  let M : OpenArmCanonicalInteractionData b.side Unit Empty H := {
    frozen := fun i ↦ openArmPinnedSamplePath b.side t (z i).2
    bathTimes := fun _ i ↦ canonicalSubperiodBathTimes τ σ F t z j i
    selfTimes := fun _ ↦ canonicalSubperiodMutualTimes t
    good := fun _ ↦ univ
    measurable_good := fun _ ↦ MeasurableSet.univ
    ends := Empty.elim
    edges := ∅
    firstArm := fun e ↦ by cases e
    secondArm := fun e ↦ by cases e
    pairTimes := Empty.elim
  }
  have hHalf (f : H) : j.val.2 = f.val.val.2 := (Finset.mem_filter.mp f.property).2.1
  have hM : DeletionCanonicalArmBathMatch M () G true (fun _ ↦ subperiodDiagonalPhase t) := by
    refine ⟨hFrozen, ?_, ?_⟩
    · intro i s q
      rw [hDiagonal]
      change _ ↔ ∃ n, (s, q) ∈ (canonicalSubperiodBathTimes τ σ F t z j i).overlap n
      simp only [canonicalSubperiodBathTimes_overlap_iff, hHalf i, true_and]
      exact ⟨fun h ↦ ⟨0, rfl, h⟩, fun ⟨_, h⟩ ↦ h.2⟩
    · intro i
      change _ = ((canonicalSubperiodBathTimes τ σ F t z j i).phase).map id
      rw [Measure.map_id, canonicalSubperiodBathTimes_phase_eq, ite_eq_left (hHalf i)]
      rfl
  let p := canonicalArmEndpoints b.side anchor true (deletionTerminalArmAnchor b.side x)
  have h := hM.torusWeight_eq_canonicalBath v T u t a x good β hβ p (mem_univ _)
  rw [canonicalSubperiodLiftedFactors_eq_localBath τ σ F t z j v anchor hRadius hRange s hConf]
  rw [openArmCanonicalBathWeight, indicator_of_mem (mem_univ _)] at h
  exact h


variable {b : Box} {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- The chart and bath estimates are needed only on the finite measured
visitor list. A distant frozen path imposes no common-chart condition. -/
structure SubperiodLocalArmBathCertificate
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (v : Interaction) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    (G : DeletionArmBathGeometry
      (subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r) J)
    (T period C gap frozenBound : ℝ) (allowed : Set (Torus b.side)) (qualityLoss : ℝ≥0∞) : Prop where
  control : DeletionTerminalArmBathControl G b.side v (fun _ ↦ subperiodDiagonalPhase D.duration)
    D.duration T period D.r D.u C gap frozenBound (localTorusPositionLift b.side (p.1 0))
    allowed qualityLoss
  static : subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val)
    (localTorusPositionLift b.side (p.1 0))
    (deletionTerminalArmEnd b.side (localTorusPositionLift b.side (p.1 0)) (p.2 0))
  frozen : ∀ (i : subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r) s,
    openArmPinnedSamplePath b.side D.duration (z.2 i).2 s 0 =
    deletionTerminalArmAnchor b.side (G.lift i s)
  overlap : ∀ i s q, G.overlap i s q ↔ s = q

set_option maxHeartbeats 1000000 in
theorem SubperiodLocalArmBathCertificate.lift_test_and_factor
    {D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side}
    {v : Interaction} {τ σ : Equiv.Perm (Fin b.particles)} {F : Finset (Fin b.particles)}
    {baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side}
    {fill : CanonicalSubperiodLift b} {z : Ω × (FrozenArm F → CanonicalSubperiodLift b)}
    {j : RemainingArm F} {p : LabelledEndpoints ⟨1, b.side⟩}
    {G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r) J}
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss : ℝ≥0∞}
    (h : SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j p G T period C gap frozenBound allowed qualityLoss)
    (hDist : torusDistance b.side (p.1 0) (p.2 0) ≤ 4 * D.r)
    (hRange : confinementRange v ≤ D.r) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    let good := deletionArmGood D.duration period a x D.r D.u (confinementRange v)
    ∀ β ∈ good,
      let s : CanonicalSubperiodLift b := (subperiodCanonicalAnchorTag τ σ j.val, a, x, β)
      s ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j ∧
      (G.mesh T D.u).torusWeight b.side v (fun _ ↦ subperiodDiagonalPhase D.duration)
          (fun ω u ↦ leg D.duration a x ω u) G.lift good β =
        canonicalSubperiodLiftedFactor b v D.duration τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ s) *
          canonicalSubperiodLiftedFactor b v D.duration τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ s) := by
  intro a x good β hβ s
  have ha : deletionTerminalArmAnchor b.side a = p.1 0 := localTorusPositionProject_lift b.side _
  have hChord : openArmLiftedNorm (x - a) ≤ 6 * D.r := by
    change ‖(WithLp.toLp 2 (fun i ↦ x i - a i) : Position)‖ ≤ _
    rw [show (fun i ↦ x i - a i) = fun i ↦ torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0) i
      from deletionTerminalArmEnd_sub b.side a (p.2 0)]
    change ‖torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0)‖ ≤ _
    rw [norm_torusLocalPosition, ha]
    exact hDist.trans (by linarith only [h.control.width_nonneg])
  have hRadius := (confinementRange_pos v).trans_le hRange
  refine ⟨retainedLift_mem_subperiodAllowedArms D F baseline fill z j _ a x h.control.time_pos
    h.control.dilute_pos h.control.dilute_le hChord h.control.coarse h.control.coarse_drift
    h.control.fine_drift h.static hβ, ?_⟩
  have hTorus := canonicalSubperiodLiftedFactors_eq_localTorusBath (J := J) τ σ F D.duration v j z.2 a x
    hRadius hRange T D.u good β hβ
  change deletionArmProjectedLift b.side D.duration a x true β ∈ deletionArmConfined b.side
    (deletionTerminalArmAnchor b.side a) (10 * D.r) →
    ∀ (G' : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j
      (deletionTerminalArmAnchor b.side a) D.r) J), _ at hTorus
  rw [ha] at hTorus
  apply hTorus _ G h.frozen h.overlap
  intro s₀
  rw [← ha]
  change torusDistance b.side (localTorusPositionProject b.side a)
    (openArmPinnedSamplePath b.side D.duration (a, x, β) s₀ 0) ≤ _
  rw [openArmPinnedSamplePath_apply]
  exact torusDistance_projected_leg_le_of_confined b.side hβ.1.1.1 s₀


section RecordedDensities

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

set_option maxHeartbeats 1100000 in
/-- The measured closed arm retains half of its free endpoint density
under the local visitor bath and static chart certificate. -/
theorem canonicalSubperiodRecordedArmDensity_halfFree_le_of_localCertificate
    (j : RemainingArm F) (p : SubperiodFrozenMarkExterior b F × Torus b.side)
    {I : Type*} [Fintype I]
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let z := canonicalSubperiodArmRecord b F p
    let pin := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val z.1
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    ∀ (G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (pin.1 0) D.r) I),
    SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j pin G T period C gap frozenBound allowed qualityLoss →
    p.2 ∈ allowed → torusDistance b.side (pin.1 0) p.2 ≤ 4 * radius → confinementRange v ≤ radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 * (2 : ℝ≥0∞)⁻¹ ≤
      canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j p := by
  intro z pin D G hCert hx hDist hRange hRoom hBudget hWinding
  have hEnd : pin.2 0 = p.2 := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.1.2, fun _ ↦ p.2) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
  have hDist' : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * D.r := by rwa [hEnd]
  have hTest := hCert.lift_test_and_factor hDist' hRange
  change ∀ β ∈ deletionArmGood r period _ (deletionTerminalArmEnd b.side _ (pin.2 0)) radius regularity
    (confinementRange v), _ at hTest
  rw [hEnd] at hTest
  exact canonicalSubperiodRecordedArmDensity_halfFree_le_of_terminalBath b v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill j p G _ hCert.control hx hDist hRoom hBudget hWinding
    (fun β hβ ↦ ⟨(hTest β hβ).1, (hTest β hβ).2.le⟩)

set_option maxHeartbeats 1100000 in
/-- The measured split arm retains half of its free pinned mass under
the same local visitor bath and static chart certificate. -/
theorem subperiodSplitTestedArmMeasure_half_le_of_localCertificate
    (root : Fin b.particles) (x y : Torus b.side) (z : SubperiodSplitFrozenArray b root F)
    (j : RemainingArm F) {I : Type*} [Fintype I]
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    ∀ (G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (pin.1 0) D.r) I),
    SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j pin G T period C gap frozenBound allowed qualityLoss →
    pin.2 0 ∈ allowed → torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * radius → confinementRange v ≤ radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (2 : ℝ≥0∞)⁻¹ ≤ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z j univ := by
  intro pin D G hCert hx hDist hRange hRoom hBudget hWinding
  have hTest := hCert.lift_test_and_factor hDist hRange
  exact subperiodSplitTestedArmMeasure_half_le_of_terminalBath b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill root x y z j G _ hCert.control hx hDist hRoom hBudget hWinding
    (fun β hβ ↦ ⟨(hTest β hβ).1, (hTest β hβ).2.le⟩)

end RecordedDensities

end
end BoseEinstein

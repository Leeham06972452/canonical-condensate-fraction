import BoseEinstein.DeletionTransportSubperiodRetainedTests

/-! # Geometric half-free certificates for the recorded subperiod arms -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

variable {b : Box} {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- The bath of the observed frozen paths and the static tests of an arm
with fixed pins in its retained chart. The actual bath time measures are
read from the two original subperiod factors. -/
structure SubperiodArmBathCertificate
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (v : Interaction) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    (G : DeletionArmBathGeometry (FrozenArm F) J) (T period C gap frozenBound : ℝ)
    (allowed : Set (Torus b.side)) (qualityLoss : ℝ≥0∞) : Prop where
  control : DeletionTerminalArmBathControl G b.side v
    (fun i ↦ (canonicalSubperiodBathTimes τ σ F D.duration z.2 j i).phase)
    D.duration T period D.r D.u C gap frozenBound (localTorusPositionLift b.side (p.1 0))
    allowed qualityLoss
  static : subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val)
    (localTorusPositionLift b.side (p.1 0))
    (deletionTerminalArmEnd b.side (localTorusPositionLift b.side (p.1 0)) (p.2 0))
  frozen : ∀ i s, openArmPinnedSamplePath b.side D.duration (z.2 i).2 s 0 =
    deletionTerminalArmAnchor b.side (G.lift i s)
  overlap : ∀ i s q, G.overlap i s q ↔ ∃ n,
    (s, q) ∈ (canonicalSubperiodBathTimes τ σ F D.duration z.2 j i).overlap n

set_option maxHeartbeats 1000000 in
theorem SubperiodArmBathCertificate.lift_test_and_factor
    {D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side}
    {v : Interaction} {τ σ : Equiv.Perm (Fin b.particles)} {F : Finset (Fin b.particles)}
    {baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side}
    {fill : CanonicalSubperiodLift b} {z : Ω × (FrozenArm F → CanonicalSubperiodLift b)}
    {j : RemainingArm F} {p : LabelledEndpoints ⟨1, b.side⟩}
    {G : DeletionArmBathGeometry (FrozenArm F) J} {T period C gap frozenBound : ℝ}
    {allowed : Set (Torus b.side)} {qualityLoss : ℝ≥0∞}
    (h : SubperiodArmBathCertificate D v τ σ F baseline fill z j p G T period C gap frozenBound allowed qualityLoss)
    (hDist : torusDistance b.side (p.1 0) (p.2 0) ≤ 4 * D.r) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    let good := deletionArmGood D.duration period a x D.r D.u (confinementRange v)
    ∀ β ∈ good,
      let s : CanonicalSubperiodLift b := (subperiodCanonicalAnchorTag τ σ j.val, a, x, β)
      s ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j ∧
      (G.mesh T D.u).torusWeight b.side v (fun i ↦ (canonicalSubperiodBathTimes τ σ F D.duration z.2 j i).phase)
          (fun ω u ↦ leg D.duration a x ω u) G.lift good β =
        canonicalSubperiodLiftedFactor b v D.duration τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ s) *
          canonicalSubperiodLiftedFactor b v D.duration τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ s) := by
  intro a x good β hβ s
  have hChord : openArmLiftedNorm (x - a) ≤ 6 * D.r := by
    change ‖(WithLp.toLp 2 (fun i ↦ x i - a i) : Position)‖ ≤ _
    rw [show (fun i ↦ x i - a i) = fun i ↦ torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0) i
      from deletionTerminalArmEnd_sub b.side a (p.2 0)]
    change ‖torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0)‖ ≤ _
    rw [norm_torusLocalPosition, show deletionTerminalArmAnchor b.side a = p.1 0
      from localTorusPositionProject_lift b.side _]
    exact hDist.trans (by linarith only [h.control.width_nonneg])
  exact ⟨retainedLift_mem_subperiodAllowedArms D F baseline fill z j _ a x h.control.time_pos
    h.control.dilute_pos h.control.dilute_le hChord h.control.coarse h.control.coarse_drift
    h.control.fine_drift h.static hβ,
    canonicalSubperiodLiftedFactors_eq_torusBath τ σ F D.duration v j z.2 G _ h.frozen h.overlap
      (fun _ ↦ rfl) a x T D.u good β hβ⟩


section RecordedDensities

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

set_option maxHeartbeats 1100000 in
/-- The measured closed arm retains half of its free endpoint density
under the exact physical bath and static chart certificate. -/
theorem canonicalSubperiodRecordedArmDensity_halfFree_le_of_certificate
    (j : RemainingArm F) (p : SubperiodFrozenMarkExterior b F × Torus b.side)
    {I : Type*} [Fintype I] (G : DeletionArmBathGeometry (FrozenArm F) I)
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let z := canonicalSubperiodArmRecord b F p
    let pin := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val z.1
    let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
    SubperiodArmBathCertificate D v τ σ F baseline fill z j pin G T period C gap frozenBound allowed qualityLoss →
    p.2 ∈ allowed → torusDistance b.side (pin.1 0) p.2 ≤ 4 * radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 * (2 : ℝ≥0∞)⁻¹ ≤
      canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j p := by
  intro z pin D hCert hx hDist hRoom hBudget hWinding
  have hEnd : pin.2 0 = p.2 := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.1.2, fun _ ↦ p.2) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
  have hDist' : torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * D.r := by rwa [hEnd]
  have hTest := hCert.lift_test_and_factor hDist'
  change ∀ β ∈ deletionArmGood r period _ (deletionTerminalArmEnd b.side _ (pin.2 0)) radius regularity
    (confinementRange v), _ at hTest
  rw [hEnd] at hTest
  exact canonicalSubperiodRecordedArmDensity_halfFree_le_of_terminalBath b v hr τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill j p G _ hCert.control hx hDist hRoom hBudget hWinding
    (fun β hβ ↦ ⟨(hTest β hβ).1, (hTest β hβ).2.le⟩)

set_option maxHeartbeats 1100000 in
/-- The measured split arm retains half of its free pinned mass under
the same physical bath and static chart certificate. -/
theorem subperiodSplitTestedArmMeasure_half_le_of_certificate
    (root : Fin b.particles) (x y : Torus b.side) (z : SubperiodSplitFrozenArray b root F)
    (j : RemainingArm F) {I : Type*} [Fintype I] (G : DeletionArmBathGeometry (FrozenArm F) I)
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    SubperiodArmBathCertificate D v τ σ F baseline fill z j pin G T period C gap frozenBound allowed qualityLoss →
    pin.2 0 ∈ allowed → torusDistance b.side (pin.1 0) (pin.2 0) ≤ 4 * radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (2 : ℝ≥0∞)⁻¹ ≤ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z j univ := by
  intro pin D hCert hx hDist hRoom hBudget hWinding
  have hTest := hCert.lift_test_and_factor hDist
  exact subperiodSplitTestedArmMeasure_half_le_of_terminalBath b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill root x y z j G _ hCert.control hx hDist hRoom hBudget hWinding
    (fun β hβ ↦ ⟨(hTest β hβ).1, (hTest β hβ).2.le⟩)

end RecordedDensities

end
end BoseEinstein

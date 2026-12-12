import BoseEinstein.CanonicalSubperiodTerminalProfileBath
import BoseEinstein.DeletionTransportSubperiodObservedBath
import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! # The full physical reach in the subperiod arm comparison -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

open private terminalLiftKernel_le_taggedPinned from BoseEinstein.CanonicalSubperiodTerminalProfileBath

/-- The direct lift bound uses the full reach of the physical test. -/
theorem DeletionTerminalArmBathControl.liftKernel_lower_of_six [Fintype F] [Fintype J]
    {G : DeletionArmBathGeometry F J} {L : SideLength} {v : Interaction}
    {phase : F → Measure (Time × Time)} {t T period r u C gap bound : ℝ}
    {a : Point} {allowed : Set (Torus L)} {loss fraction : ℝ≥0∞}
    (h : DeletionTerminalArmBathControl G L v phase t T period r u C gap bound a allowed loss)
    {x : Torus L} (hx : x ∈ allowed)
    (hReach : torusDistance L (deletionTerminalArmAnchor L a) x ≤ 6 * r)
    (hBudget : fraction ≤ 1 - (loss + DeletionArmBathGeometry.bathLoss T C u)) :
    fraction * deletionArmDirectGaussian t (torusLocalPosition L (deletionTerminalArmAnchor L a) x) ≤
      deletionTerminalArmLiftKernel G L v phase t T period r u a x := by
  let y := deletionTerminalArmEnd L a x
  have hChord : openArmLiftedNorm (y - a) ≤ 6 * r := by
    rwa [openArmLiftedNorm_terminalChart_sub]
  have hK := G.retainedLiftedKernel_bounds L v phase h.phase a y h.time_pos h.time_le
    h.dilute_pos h.dilute_le h.width_nonneg hChord h.coarse h.coarse_drift h.fine_drift h.duration h.regular
    (h.covers x hx) h.separated h.radius h.arm_clock h.frozen_clock h.interior h.common_lift h.box_room
    h.sample_count loss fraction (h.quality x hx) hBudget
  have hLo := hK.1
  change fraction * deletionArmDirectGaussian t (fun j ↦ y j - a j) ≤ _ at hLo
  rwa [deletionTerminalArmEnd_sub L a x] at hLo

theorem subperiodRetainedStaticTests_reach {b : Box} {Ω : Type*} [MeasurableSpace Ω]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    (hEnd : p.2 0 = D.markPosition z.1 j.val.1 j.val.2)
    {tag : Fin b.particles × Fin 2} {x : Point}
    (h : subperiodRetainedStaticTests D F baseline fill z j tag (localTorusPositionLift b.side (p.1 0)) x) :
    torusDistance b.side (p.1 0) (p.2 0) ≤ 6 * D.r := by
  have hReach := h.1
  change ¬ 6 * D.r < torusDistance b.side
    (localTorusPositionProject b.side (localTorusPositionLift b.side (p.1 0)))
      (D.markPosition z.1 j.val.1 j.val.2) at hReach
  rw [localTorusPositionProject_lift, ← hEnd] at hReach
  exact le_of_not_gt hReach

set_option maxHeartbeats 1000000 in
/-- The actual good lift passes the tested arm and carries its two
physical bath factors at every endpoint admitted by Rule 1. -/
theorem SubperiodLocalArmBathCertificate.lift_test_and_factor_of_observedEnd
    {b : Box} {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    {D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side}
    {v : Interaction} {τ σ : Equiv.Perm (Fin b.particles)} {F : Finset (Fin b.particles)}
    {baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side}
    {fill : CanonicalSubperiodLift b} {z : Ω × (FrozenArm F → CanonicalSubperiodLift b)}
    {j : RemainingArm F} {p : LabelledEndpoints ⟨1, b.side⟩}
    {G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r) J}
    {T period C gap bound : ℝ} {allowed : Set (Torus b.side)} {loss : ℝ≥0∞}
    (h : SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j p G T period C gap bound allowed loss)
    (hEnd : p.2 0 = D.markPosition z.1 j.val.1 j.val.2) (hRange : confinementRange v ≤ D.r) :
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
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact subperiodRetainedStaticTests_reach D F baseline fill z j p hEnd h.static
  refine ⟨retainedLift_mem_subperiodAllowedArms D F baseline fill z j _ a x h.control.time_pos
    h.control.dilute_pos h.control.dilute_le hChord h.control.coarse h.control.coarse_drift
    h.control.fine_drift h.static hβ, ?_⟩
  have hTorus := canonicalSubperiodLiftedFactors_eq_localTorusBath (J := J) τ σ F D.duration v j z.2 a x
    ((confinementRange_pos v).trans_le hRange) hRange T D.u good β hβ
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

set_option maxHeartbeats 1200000 in
/-- With a quarter-box chart and the loss budget, the tested arm retains
half its free pinned mass over the entire physical reach. -/
theorem subperiodSplitTestedArmMeasure_half_le_of_observedEnd
    (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) (root : Fin b.particles) (x y : Torus b.side)
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F) {J : Type*} [Fintype J]
    {T period C gap bound : ℝ} {allowed : Set (Torus b.side)} {loss fraction : ℝ≥0∞} :
    let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    ∀ (G : DeletionArmBathGeometry (subperiodLocalFrozenBath F D.duration z.2 j (pin.1 0) D.r) J),
    SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j pin G T period C gap bound allowed loss →
    pin.2 0 ∈ allowed → confinementRange v ≤ radius → 6 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (loss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (2 : ℝ≥0∞)⁻¹ ≤ subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z j univ := by
  intro pin D G hCert hx hRange hRoom hBudget hWinding
  have hEnd : pin.2 0 = D.markPosition z.1 j.val.1 j.val.2 := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  let a := localTorusPositionLift b.side (pin.1 0)
  have ha : deletionTerminalArmAnchor b.side a = pin.1 0 := localTorusPositionProject_lift b.side _
  have hReach := subperiodRetainedStaticTests_reach D F baseline fill z j pin hEnd hCert.static
  change torusDistance b.side (pin.1 0) (pin.2 0) ≤ 6 * radius at hReach
  have hReach' : torusDistance b.side (deletionTerminalArmAnchor b.side a) (pin.2 0) ≤ 6 * radius := by
    rwa [ha]
  have hLo := hCert.control.liftKernel_lower_of_six hx hReach' hBudget
  let tag := subperiodCanonicalAnchorTag τ σ j.val
  let S := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
  let w := S.indicator (fun s ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (z, s))
  have hS : MeasurableSet S := measurable_prodMk_left (x := z)
    ((D.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed
      Finset.univ F D.markPosition D.measurable_markPositions fill j)
  have hw : Measurable w :=
    ((measurable_subperiodSplitArmWeight b root v τ σ F j).comp measurable_prodMk_left).indicator hS
  have hTest := hCert.lift_test_and_factor_of_observedEnd hEnd hRange
  have hInto := terminalLiftKernel_le_taggedPinned tag b.side v hr pin hw G
    (fun _ ↦ subperiodDiagonalPhase D.duration) T period radius regularity (fun β hβ ↦ by
      have h := hTest β hβ
      change _ ≤ S.indicator _ (tag, a, deletionTerminalArmEnd b.side a (pin.2 0), β)
      rw [indicator_of_mem h.1, subperiodSplitArmWeight_eq_canonical]
      exact h.2.le)
  let q := torusLocalPosition b.side (pin.1 0) (pin.2 0)
  change fraction * deletionArmDirectGaussian r
      (torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (pin.2 0)) ≤
    deletionTerminalArmLiftKernel G b.side v (fun _ ↦ subperiodDiagonalPhase D.duration)
      r T period radius regularity a (pin.2 0) at hLo
  have hNorm : ‖q‖ ≤ 6 * radius := by simpa only [q, norm_torusLocalPosition] using hReach
  have hQuarter (k : Fin 3) : |q k| ≤ b.side.val / 4 :=
    (abs_position_apply_le_norm q k).trans (hNorm.trans hRoom)
  have hProj (k : Fin 3) : (q k : AddCircle b.side.val) = (pin.2 0) k - (pin.1 0) k :=
    eq_sub_iff_add_eq.mpr (congrFun (torusProjectLocalPosition_torusLocalPosition b.side (pin.1 0) (pin.2 0)) k)
  let H := freeTorusHeatKernel b.side r (pin.1 0) (pin.2 0)
  let M := ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag b.side hr pin
  have hFree := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding b.side hr
    (pin.1 0) (pin.2 0) (fun k ↦ q k) hProj hQuarter
  have hMass : H * (2 : ℝ≥0∞)⁻¹ ≤ H * M := calc
    _ ≤ (deletionArmDirectGaussian r (fun k ↦ q k) *
        ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3)) * (2 : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right hFree bot_le
    _ ≤ fraction * deletionArmDirectGaussian r (fun k ↦ q k) := by
      rw [mul_assoc, mul_comm fraction]
      exact mul_le_mul_of_nonneg_left hWinding bot_le
    _ ≤ deletionTerminalArmLiftKernel G b.side v (fun _ ↦ subperiodDiagonalPhase D.duration)
        r T period radius regularity a (pin.2 0) := by simpa only [ha] using hLo
    _ ≤ H * M := hInto
  have hPos : H ≠ 0 := by
    have h := (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ hr pin).1
    exact (by simpa only [H, bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one] using h : 0 < H).ne'
  have hTop : H ≠ ∞ := freeTorusHeatKernel_ne_top b.side hr _ _
  have hMean : (2 : ℝ≥0∞)⁻¹ ≤ M := by
    have h' := mul_le_mul_of_nonneg_left hMass (show 0 ≤ H⁻¹ from bot_le)
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hPos hTop, one_mul] using h'
  change _ ≤ ((openArmTaggedLiftedPinnedKernel tag b.side hr pin).restrict S).withDensity
    (fun s ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (z, s)) univ
  rwa [← withDensity_indicator hS, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end
end BoseEinstein

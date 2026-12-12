import BoseEinstein.DeletionTransportLiftedDirectContribution
import BoseEinstein.DeletionTransportSplitCutoffMesh

/-! # Retained-bath lower bounds for the actual subperiod arm factors -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000 in
/-- With the centered endpoint lift and sufficient winding budget, the
retained terminal bath yields half of the free heat in a tagged pinned
sample. The comparison is a pointwise comparison of lift weights. -/
theorem openArmTaggedLiftedPinnedKernel_halfFree_le_of_terminalBath
    {B F J : Type*} [MeasurableSpace B] [Fintype F] [Fintype J]
    (tag : B) (L : SideLength) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints ⟨1, L⟩) {w : OpenArmPhysicalArm B → ℝ≥0∞} (hw : Measurable w)
    (G : DeletionArmBathGeometry F J) (phaseLaw : F → Measure (Time × Time))
    {T period radius u C gap frozenBound : ℝ} {allowed : Set (Torus L)} {qualityLoss fraction : ℝ≥0∞} :
    let a := localTorusPositionLift L (p.1 0)
    let x := p.2 0
    let y := deletionTerminalArmEnd L a x
    let good := deletionArmGood t period a y radius u (confinementRange v)
    DeletionTerminalArmBathControl G L v phaseLaw t T period radius u C gap frozenBound a allowed qualityLoss →
    x ∈ allowed → torusDistance L (p.1 0) x ≤ 4 * radius → 4 * radius ≤ L.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C u) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L t) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (∀ β ∈ good, (G.mesh T u).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β ≤
      w (tag, a, y, β)) →
    freeTorusHeatKernel L t (p.1 0) x * (2 : ℝ≥0∞)⁻¹ ≤
      freeTorusHeatKernel L t (p.1 0) x * ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag L ht p := by
  intro a x y good hControl hx hDistance hRoom hBudget hWinding hMatch
  have ha : deletionTerminalArmAnchor L a = p.1 0 := localTorusPositionProject_lift L _
  have hy : localTorusPositionProject L y = x := deletionTerminalArmEnd_projects L a x
  let z := torusLocalPosition L (p.1 0) x
  have hNorm : ‖z‖ ≤ 4 * radius := by simpa only [z, norm_torusLocalPosition] using hDistance
  have hQuarter (j : Fin 3) : |z j| ≤ L.val / 4 :=
    (abs_position_apply_le_norm z j).trans (hNorm.trans hRoom)
  have hProj (j : Fin 3) : (z j : AddCircle L.val) = x j - (p.1 0) j := by
    apply eq_sub_iff_add_eq.mpr
    exact congrFun (torusProjectLocalPosition_torusLocalPosition L (p.1 0) x) j
  have hFree := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding L ht
    (p.1 0) x (fun j ↦ z j) hProj hQuarter
  have hDistance' : torusDistance L (deletionTerminalArmAnchor L a) x ≤ 4 * radius := by rwa [ha]
  have hLo := (hControl.liftKernel_bounds hx hDistance' hBudget).1
  have hDirect := openArmTaggedLiftedPinnedKernel_directContribution_le tag L ht p y hy hw
  calc
    _ ≤ (deletionArmDirectGaussian t (fun j ↦ z j) *
        ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L t) ^ 3)) * (2 : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right hFree bot_le
    _ ≤ fraction * deletionArmDirectGaussian t (fun j ↦ z j) := by
      rw [mul_assoc, mul_comm fraction]
      exact mul_le_mul_of_nonneg_left hWinding bot_le
    _ ≤ deletionTerminalArmLiftKernel G L v phaseLaw t T period radius u a x := by
      simpa only [ha] using hLo
    _ ≤ deletionArmDirectGaussian t (fun j ↦ y j - a j) *
        (∫⁻ β, w (tag, a, y, β) ∂Bridge.law) := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply lintegral_mono
      intro β
      change (G.mesh T u).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β ≤ _
      by_cases hβ : β ∈ good
      · exact hMatch β hβ
      · have hZero : (G.mesh T u).torusWeight L v phaseLaw (fun ω s ↦ leg t a y ω s) G.lift good β = 0 := by
          cases v with
          | bounded w => simp only [OpenArmBathMesh.torusWeight, openArmBathSoftWeight, indicator_of_notMem hβ]
          | hardSphere c =>
            change (good \ (G.mesh T u).torusContacts L (fun ω s ↦ leg t a y ω s)
              G.lift c.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) β = 0
            exact indicator_of_notMem (fun hh ↦ hβ hh.1) _
        rw [hZero]
        exact bot_le
    _ ≤ _ := hDirect

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Arm" => CanonicalSubperiodLift b
local notation "closedData" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "weight" => canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1000000 in
/-- Half-free comparison for the actual closed recorded density. On the
chosen winding the test must pass and the physical frozen factors must
dominate the bath weight. The probability and Gaussian constants then
follow from the checked mesh and winding bounds. -/
theorem canonicalSubperiodRecordedArmDensity_halfFree_le_of_terminalBath
    {I J : Type*} [Fintype I] [Fintype J] (j : RemainingArm F)
    (p : SubperiodFrozenMarkExterior b F × Torus b.side)
    (G : DeletionArmBathGeometry I J) (phaseLaw : I → Measure (Time × Time))
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let z := canonicalSubperiodArmRecord b F p
    let pin := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j.val z.1
    let a := localTorusPositionLift b.side (pin.1 0)
    let y := deletionTerminalArmEnd b.side a p.2
    let good := deletionArmGood r period a y radius regularity (confinementRange v)
    let D := closedData
    DeletionTerminalArmBathControl G b.side v phaseLaw r T period radius regularity C gap frozenBound
      a allowed qualityLoss →
    p.2 ∈ allowed → torusDistance b.side (pin.1 0) p.2 ≤ 4 * radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (∀ β ∈ good,
      let s : Arm := (subperiodCanonicalAnchorTag τ σ j.val, a, y, β)
      s ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j ∧
        (G.mesh T regularity).torusWeight b.side v phaseLaw (fun ω u ↦ leg r a y ω u) G.lift good β ≤
          canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ s) *
          canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ s)) →
    canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val p.2 * (2 : ℝ≥0∞)⁻¹ ≤ density j p := by
  intro z pin a y good D hControl hx hDistance hRoom hBudget hWinding hMatch
  have hPinStart : pin.1 0 = (subperiodHalfAt p.1.1.1.2 j.val.2).1
      ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1) := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    rfl
  have hPinEnd : pin.2 0 = p.2 := by
    unfold pin
    rw [subperiodOuterArmEndpoint_canonical]
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.1.2, fun _ ↦ p.2) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
  let tag := subperiodCanonicalAnchorTag τ σ j.val
  let w (s : Arm) := weight j (p, s)
  have hw : Measurable w :=
    (measurable_canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill j).comp measurable_prodMk_left
  have hKernel := openArmTaggedLiftedPinnedKernel_halfFree_le_of_terminalBath tag b.side v hr pin hw
    G phaseLaw (T := T) (period := period) (radius := radius) (u := regularity) (C := C) (gap := gap)
    (frozenBound := frozenBound) (allowed := allowed) (qualityLoss := qualityLoss) (fraction := fraction)
  simp only [hPinEnd] at hKernel
  have h := hKernel hControl hx hDistance hRoom hBudget hWinding (by
    intro β hβ
    have h := hMatch β hβ
    let S : Set ((SubperiodFrozenMarkExterior b F × Torus b.side) × Arm) :=
      {q | q.2 ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition
        fill (canonicalSubperiodArmRecord b F q.1) j}
    change _ ≤ S.indicator _ (p, tag, a, y, β)
    rw [indicator_of_mem (show (p, tag, a, y, β) ∈ S from h.1)]
    exact h.2)
  rw [hPinStart] at h
  exact h


set_option maxHeartbeats 1100000 in
/-- The split tested mass retains at least half of the pinned law under
the same lifted bath comparison and winding budget as the closed factor. -/
theorem subperiodSplitTestedArmMeasure_half_le_of_terminalBath
    {I J : Type*} [Fintype I] [Fintype J] (root : Fin b.particles) (x₀ y₀ : Torus b.side)
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F)
    (G : DeletionArmBathGeometry I J) (phaseLaw : I → Measure (Time × Time))
    {T period C gap frozenBound : ℝ} {allowed : Set (Torus b.side)} {qualityLoss fraction : ℝ≥0∞} :
    let pin := subperiodSplitArmPins b root τ σ x₀ y₀ j.val z.1
    let a := localTorusPositionLift b.side (pin.1 0)
    let x := pin.2 0
    let y := deletionTerminalArmEnd b.side a x
    let good := deletionArmGood r period a y radius regularity (confinementRange v)
    let D := subperiodSplitFreezeData b root x₀ y₀ r radius regularity clearance anchorCap visitorCap
    DeletionTerminalArmBathControl G b.side v phaseLaw r T period radius regularity C gap frozenBound
      a allowed qualityLoss →
    x ∈ allowed → torusDistance b.side (pin.1 0) x ≤ 4 * radius → 4 * radius ≤ b.side.val / 4 →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C regularity) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤ fraction →
    (∀ β ∈ good,
      let s : Arm := (subperiodCanonicalAnchorTag τ σ j.val, a, y, β)
      s ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j ∧
        (G.mesh T regularity).torusWeight b.side v phaseLaw (fun ω u ↦ leg r a y ω u) G.lift good β ≤
          canonicalSubperiodLiftedFactor b v r τ σ F 0 (.inr (.inl j)) z.2 (fun _ ↦ s) *
          canonicalSubperiodLiftedFactor b v r τ σ F 1 (.inr (.inl j)) z.2 (fun _ ↦ s)) →
    (2 : ℝ≥0∞)⁻¹ ≤ subperiodSplitTestedArmMeasure b root v τ σ F hr x₀ y₀ radius regularity clearance
      anchorCap visitorCap baseline Finset.univ fill z j univ := by
  intro pin a x y good D hControl hx hDistance hRoom hBudget hWinding hMatch
  let tag := subperiodCanonicalAnchorTag τ σ j.val
  let S := (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill z j
  let w := S.indicator (fun s ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (z, s))
  have hS : MeasurableSet S := measurable_prodMk_left (x := z)
    ((D.dynamicGeometry baseline).measurableSet_recordedSectionArmAllowed
      Finset.univ F D.markPosition D.measurable_markPositions fill j)
  have hw : Measurable w :=
    ((measurable_subperiodSplitArmWeight b root v τ σ F j).comp measurable_prodMk_left).indicator hS
  have h := openArmTaggedLiftedPinnedKernel_halfFree_le_of_terminalBath tag b.side v hr pin hw G phaseLaw
    hControl hx hDistance hRoom hBudget hWinding (by
      intro β hβ
      have h := hMatch β hβ
      change _ ≤ S.indicator _ (tag, a, y, β)
      rw [indicator_of_mem h.1, subperiodSplitArmWeight_eq_canonical]
      exact h.2)
  let H := freeTorusHeatKernel b.side r (pin.1 0) x
  have hPos : H ≠ 0 := by
    have h := (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ hr pin).1
    exact (by simpa only [H, x, bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one] using h : 0 < H).ne'
  have hTop : H ≠ ∞ := freeTorusHeatKernel_ne_top b.side hr _ _
  have hMean : (2 : ℝ≥0∞)⁻¹ ≤ ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag b.side hr pin := by
    change H * (2 : ℝ≥0∞)⁻¹ ≤ H * ∫⁻ s, w s ∂openArmTaggedLiftedPinnedKernel tag b.side hr pin at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ H⁻¹ from bot_le)
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hPos hTop, one_mul] using h'
  change _ ≤ ((openArmTaggedLiftedPinnedKernel tag b.side hr pin).restrict S).withDensity
    (fun s ↦ subperiodSplitArmWeight b root v (r := r) τ σ F j (z, s)) univ
  rwa [← withDensity_indicator hS, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end
end BoseEinstein

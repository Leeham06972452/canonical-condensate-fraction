import BoseEinstein.WarmTransportEndpointFlatnessFactor
import BoseEinstein.WarmTransportEndpointFlatnessArmPass
import BoseEinstein.CanonicalSubperiodTerminalProfileBath

/-! Centered Gaussian lower comparisons for the actual whole-period root arms. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Bridge
open scoped ENNReal Classical

open private openRootTrialArm openRootTestedArmWeight measurable_openRootTestedArmWeight
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
open private terminalLiftKernel_le_taggedPinned from BoseEinstein.CanonicalSubperiodTerminalProfileBath

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "L" => b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "τ" => s.armDuration.val
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm F)

set_option maxHeartbeats 1200000 in
/-- A certified centered lift contributes to the actual whole-period root kernel
with the same Gaussian and phase clock used by the terminal cube estimate. -/
theorem warmTransportRootArmKernel_directLower_of_bathControl
    (z : Z) (d : Fin 2) (x : Torus L) {I J : Type*} [Fintype I] [Fintype J]
    (G : DeletionArmBathGeometry I J) (phaseLaw : I → Measure (Wiener.Time × Wiener.Time))
    (T period C gap frozenBound : ℝ) (allowed : Set (Torus L))
    (qualityLoss fraction : ℝ≥0∞) :
    let a := localTorusPositionLift L (s.rootRecordAnchor t d z)
    let y := deletionTerminalArmEnd L a x
    let good := deletionArmGood τ period a y r reg (confinementRange v)
    let j := rootArm d
    let w := openRootTestedArmWeight s t.root v x x r reg clearance cap visitors F fill j
    DeletionTerminalArmBathControl G L v phaseLaw τ T period r reg C gap frozenBound a allowed qualityLoss →
    x ∈ allowed → torusDistance L (s.rootRecordAnchor t d z) x ≤ 4 * r →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C reg) →
    (∀ ω ∈ good, (G.mesh T reg).torusWeight L v phaseLaw (fun u q ↦ leg τ a y u q) G.lift good ω ≤
      w (z, (s.freezeArmIndex j.val, a, y, ω))) →
    fraction * deletionArmDirectGaussian τ (torusLocalPosition L (s.rootRecordAnchor t d z) x) ≤
      s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d x := by
  intro a y good j w hBath hx hDist hFraction hDom
  let p : LabelledEndpoints ⟨1, L⟩ := (fun _ ↦ s.rootRecordAnchor t d z, fun _ ↦ x)
  let κ := openRootTrialArm s t.root x x F j
  have hPins : s.freezePins (s.freezeArmIndex j.val) ((s.splitRootExposed t.root).symm (x, z.1.1)) = p := by
    have hRoot : (s.freezeArmIndex j.val).1 = t.root := rfl
    rw [s.freezePins_insertRootExposed, dite_eq_left hRoot]
    unfold p rootRecordAnchor observedFreezeAnchor
    rw [s.freezePins_insertRootExposed]
  have hRef : κ z = openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) L s.armDuration.property p := by
    simp only [κ, openRootTrialArm, openRootFreezeArmKernel, openRootLiftedArmKernel, freezeArmKernel,
      Kernel.comap_apply, ite_self]
    rw [hPins]
  have hW : Measurable w :=
    measurable_openRootTestedArmWeight s t.root v x x r reg clearance cap visitors F fill j
  have hMass : s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors F fill j z univ =
      ∫⁻ u, w (z, u) ∂κ z := by
    have h : Measurable (Function.uncurry (Function.curry w)) := by
      simpa only [Function.uncurry_curry] using hW
    rw [openRootTestedArmKernel, Kernel.withDensity_apply _ h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  have hAnchor : deletionTerminalArmAnchor L a = s.rootRecordAnchor t d z :=
    localTorusPositionProject_lift L _
  have hLower := (hBath.liftKernel_bounds hx (hAnchor.symm ▸ hDist) hFraction).1
  rw [hAnchor] at hLower
  have hInto := terminalLiftKernel_le_taggedPinned (s.freezeArmIndex j.val) L v s.armDuration.property p
    (hW.comp (measurable_prodMk_left (x := z))) G phaseLaw T period r reg hDom
  refine hLower.trans (hInto.trans_eq ?_)
  change freeTorusHeatKernel L τ (s.rootRecordAnchor t d z) x *
    (∫⁻ u, w (z, u) ∂openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) L s.armDuration.property p) = _
  rw [← hRef, ← hMass, warmTransportRootArmKernel, s.openRootOneArmHeat_eq_anchorHeat t z d x]

set_option maxHeartbeats 1200000 in
/-- At a newly allowed endpoint, the centered bridge passes all actual
individual tests. Only the unary interaction comparison remains to be
shown for the chosen local frozen bath. -/
theorem warmTransportRootArmKernel_directLower_of_permittedBath
    (z : Z) (d : Fin 2) (ξ x : Torus L)
    (hPos : s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d ξ ≠ 0)
    (hClear : x ∈ s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill z d)
    {I J : Type*} [Fintype I] [Fintype J]
    (G : DeletionArmBathGeometry I J) (phaseLaw : I → Measure (Wiener.Time × Wiener.Time))
    (T period C gap frozenBound : ℝ) (allowed : Set (Torus L))
    (qualityLoss fraction : ℝ≥0∞) :
    let a := localTorusPositionLift L (s.rootRecordAnchor t d z)
    let y := deletionTerminalArmEnd L a x
    let good := deletionArmGood τ period a y r reg (confinementRange v)
    let j := rootArm d
    DeletionTerminalArmBathControl G L v phaseLaw τ T period r reg C gap frozenBound a allowed qualityLoss →
    x ∈ allowed → torusDistance L (s.rootRecordAnchor t d z) x ≤ 4 * r →
    fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C reg) →
    (∀ ω ∈ good, (G.mesh T reg).torusWeight L v phaseLaw (fun u q ↦ leg τ a y u q) G.lift good ω ≤
      s.openRootFreezeUnaryDensity t.root v x F j (z, (s.freezeArmIndex j.val, a, y, ω))) →
    fraction * deletionArmDirectGaussian τ (torusLocalPosition L (s.rootRecordAnchor t d z) x) ≤
      s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d x := by
  intro a y good j hBath hx hDist hFraction hDom
  obtain ⟨old, hOld, hTag, hAnchor⟩ := s.exists_warmTerminalAllowed_fitted t r reg clearance cap visitors fill
    v z d ξ hPos
  apply s.warmTransportRootArmKernel_directLower_of_bathControl t v r reg clearance cap visitors fill z d x
    G phaseLaw T period C gap frozenBound allowed qualityLoss fraction hBath hx hDist hFraction
  intro ω hω
  have hRange : torusDistance L (s.rootRecordAnchor t d z) x ≤ 6 * r :=
    hDist.trans (by linarith only [hBath.width_nonneg])
  have hTest := s.warmTerminalCenteredSample_mem_allowed t r reg clearance cap visitors fill z d ξ x old
    hOld hTag hAnchor hBath.dilute_pos hBath.dilute_le hBath.width_nonneg hBath.coarse
    hBath.coarse_drift hBath.fine_drift hRange hClear period (confinementRange v) ω hω
  have hAt : (z, (s.freezeArmIndex j.val, a, y, ω)) ∈ {p : Z × s.FreezeArm | p.2 ∈
      (s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill).allowedArms
        Finset.univ F (s.openRootPhysicalFreezeEnds t.root x x) fill p.1 j} := hTest
  unfold openRootTestedArmWeight
  rw [indicator_of_mem hAt]
  exact hDom ω hω

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.OpenArmWholePeriodOpenUnaryBathAdmission
import BoseEinstein.WarmTransportEndpointFlatnessDirect

/-! The actual warm root kernel receives a centered Gaussian contribution at a permitted moved pin. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open OAI.HardSphere.Bridge
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal Classical

open private openRootTestedArmWeight measurable_openRootTestedArmWeight openRootTrialArm
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
open private withPins measurableSet_withPins withPins_ae from BoseEinstein.DeletionTransportArmBathFromGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "L" => b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "τ" => s.armDuration.val
local notation "h₀" => s.halfTime.val
local notation "rootArm" => fun d : Fin 2 ↦ (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm F)
local notation "anchor" => s.rootRecordAnchor t
local notation "pin" => fun x z d ↦ s.openRootAcceptedPins t x x z (rootArm d)
local notation "allowed" => fun x z d ↦ OpenArmLocalVertexFreezeGeometry.allowedArms
  (s.openRootPhysicalFreezeGeometry t.root x r reg clearance cap visitors fill) Finset.univ F
  (s.openRootPhysicalFreezeEnds t.root x x) fill z (rootArm d)
local notation "unary" => fun x d ↦ s.openRootFreezeUnaryDensity t.root v x F (rootArm d)

omit [Fintype s.Exterior] in
private theorem openRootAcceptedPins_diagonal (z : Z) (d : Fin 2) (x : Torus L) :
    pin x z d = (fun _ ↦ anchor d z, fun _ ↦ x) := by
  have ha : (pin x z d).1 0 = anchor d z := by
    change (s.freezePins (s.freezeArmIndex (t.root,d)) ((s.splitRootExposed t.root).symm
      ((if (s.freezeArmIndex (t.root,d)).2 then x else x), z.1.1))).1 0 = _
    rw [ite_self, s.freezePins_insertRootExposed]
    unfold rootRecordAnchor observedFreezeAnchor
    rw [s.freezePins_insertRootExposed]
  have hm : (pin x z d).2 0 = x := by
    rw [s.openRootAcceptedPins_mark t x x z (rootArm d)]
    simp only [openRootPhysicalFreezeEnds, ite_self, ite_true]
  exact Prod.ext (funext fun i ↦ (Fin.eq_zero i).symm ▸ ha) (funext fun i ↦ (Fin.eq_zero i).symm ▸ hm)

set_option maxHeartbeats 1200000 in
/-- A measurable set of admitted, interaction-free centered draws gives
a direct Gaussian contribution to the actual unnormalized root kernel. -/
theorem warmTransportRootArmKernel_directLower_of_event
    (z : Z) (d : Fin 2) (x : Torus L) (Q : Set Bridge.Noise)
    (hQ : MeasurableSet Q) (fraction : ℝ≥0∞) (hFraction : fraction ≤ law Q) :
    let a := localTorusPositionLift L (anchor d z)
    let y := deletionTerminalArmEnd L a x
    (∀ ω ∈ Q, let p : s.FreezeArm := (s.freezeArmIndex (t.root,d), a,y,ω)
      p ∈ allowed x z d ∧ unary x d (z,p) = 1) →
    fraction * deletionArmDirectGaussian τ (torusLocalPosition L (anchor d z) x) ≤
      s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d x := by
  intro a y hOn
  let j := rootArm d
  let w := openRootTestedArmWeight s t.root v x x r reg clearance cap visitors F fill j
  let p := pin x z d
  have hp := openRootAcceptedPins_diagonal s t z d x
  have hPin₀ : p.1 0 = anchor d z := by rw [show p = _ from hp]
  have hPin₁ : p.2 0 = x := by rw [show p = _ from hp]
  have hProj : localTorusPositionProject L y = p.2 0 :=
    (deletionTerminalArmEnd_projects L a x).trans hPin₁.symm
  have hW : Measurable w :=
    measurable_openRootTestedArmWeight s t.root v x x r reg clearance cap visitors F fill j
  have hDraw : law Q ≤ ∫⁻ ω, w (z, s.freezeArmIndex j.val, a, y, ω) ∂law := by
    rw [← lintegral_indicator_one hQ]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ Q
    · obtain ⟨hAllowed,hUnary⟩ := hOn ω hω
      have hw : w (z, s.freezeArmIndex j.val, a, y, ω) = 1 := by
        have hAt : (z, s.freezeArmIndex j.val, a, y, ω) ∈
            {p : Z × s.FreezeArm | p.2 ∈ allowed x p.1 d} := hAllowed
        unfold w openRootTestedArmWeight
        rw [indicator_of_mem hAt]
        exact hUnary
      change Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ w (z, s.freezeArmIndex j.val, a, y, ω)
      rw [indicator_of_mem hω, hw]
    · rw [indicator_of_notMem hω]
      exact bot_le
  have hDirect := openArmTaggedLiftedPinnedKernel_directContribution_le (s.freezeArmIndex j.val) L
    s.armDuration.property p y hProj (hW.comp (measurable_prodMk_left (x := z)))
  rw [hPin₀] at hDirect
  change deletionArmDirectGaussian τ (fun i ↦ y i - a i) *
    (∫⁻ ω, w (z,s.freezeArmIndex j.val,a,y,ω) ∂law) ≤ _ at hDirect
  rw [deletionTerminalArmEnd_sub, show deletionTerminalArmAnchor L a = anchor d z from localTorusPositionProject_lift L _]
    at hDirect
  let κ := openRootTrialArm s t.root x x F j
  have hRef : κ z = openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) L s.armDuration.property p := rfl
  have hMass : s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors F fill j z univ =
      ∫⁻ u, w (z, u) ∂κ z := by
    have h : Measurable (Function.uncurry (Function.curry w)) := by
      simpa only [Function.uncurry_curry] using hW
    rw [openRootTestedArmKernel, Kernel.withDensity_apply _ h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [hPin₁, ← hRef, Function.comp_def, ← hMass] at hDirect
  calc
    _ ≤ (∫⁻ ω, w (z,s.freezeArmIndex j.val,a,y,ω) ∂law) *
        deletionArmDirectGaussian τ (torusLocalPosition L (anchor d z) x) :=
      mul_le_mul_of_nonneg_right (hFraction.trans hDraw) bot_le
    _ ≤ _ := by
      rw [mul_comm, warmTransportRootArmKernel, s.openRootOneArmHeat_eq_anchorHeat t z d x]
      exact hDirect

end
end BoseEinstein.OpenArmWholePeriodStitch

import BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
import BoseEinstein.DeletionTransportRetainedDensityFromKernels
import BoseEinstein.TorusHeatConvolution

/-! # Heat-kernel control of a warm terminal pair -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The normalization of an excluded, tested pair is bounded above by
the heat kernel that connects its anchors. -/
theorem warmTransportEndpointPair_lintegral_le_heatKernel
    (L : SideLength) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (a₀ a₁ : Torus L) (K₀ K₁ : Torus L → ℝ≥0∞) (allowed : Set (Torus L))
    (h₀ : ∀ x, K₀ x ≤ freeTorusHeatKernel L t₀ a₀ x)
    (h₁ : ∀ x, K₁ x ≤ freeTorusHeatKernel L t₁ a₁ x) :
    (∫⁻ x, allowed.indicator (fun x ↦ K₀ x * K₁ x) x) ≤
      freeTorusHeatKernel L (t₀ + t₁) a₀ a₁ := by
  rw [← lintegral_freeTorusHeatKernel_convolution L ht₀ ht₁ a₀ a₁]
  apply lintegral_mono
  intro x
  change _ ≤ freeTorusHeatKernel L t₀ a₀ x * freeTorusHeatKernel L t₁ x a₁
  rw [freeTorusHeatKernel_symm L t₁ x a₁]
  exact (indicator_le_self' (fun _ _ ↦ bot_le) x).trans (mul_le_mul' (h₀ x) (h₁ x))

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "rootArm" => fun d : Fin 2 ↦
  (Subtype.mk (t.root, d) t.root_unfrozen : RemainingArm t.frozen)
local notation "anchor" => s.rootRecordAnchor t

/-- Read the root's free heat with the anchor first, in both chronological
orientations. -/
theorem openRootOneArmHeat_eq_anchorHeat (z : Z) (d : Fin 2) (x : Torus b.side) :
    s.openRootOneArmHeat t x x z (t.root, d) =
      freeTorusHeatKernel b.side s.armDuration.val (anchor d z) x := by
  let j := s.freezeArmIndex (t.root, d)
  let p := (s.splitRootExposed t.root).symm (x, z.1.1)
  let p₀ := (s.splitRootExposed t.root).symm (0, z.1.1)
  have hRoot : j.1 = t.root := rfl
  have hPins : s.freezePins j p = (fun _ ↦ anchor d z, fun _ ↦ x) := by
    simp only [p, s.freezePins_insertRootExposed, hRoot, dite_true]
    have hAnchor : (s.freezePins j p₀).1 0 = anchor d z := rfl
    simp only [p₀, s.freezePins_insertRootExposed] at hAnchor
    rw [hAnchor]
  have hHeat (w : LabelledEndpoints ⟨1, b.side⟩) :
      bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1) w =
        freeTorusHeatKernel b.side s.armDuration.val (w.1 0) (w.2 0) := by
    rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
  unfold openRootOneArmHeat openRootArmPins
  simp only [ite_self]
  change bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
    (s.armEndpoints p j) = _
  rw [hHeat]
  unfold freezePins at hPins
  by_cases hj : j.2 = true
  · rw [ite_eq_left hj] at hPins
    rw [hPins]
  · rw [ite_eq_right hj] at hPins
    have hSwap := congrArg Prod.swap hPins
    simp only [Prod.swap_swap, Prod.swap_prod_mk] at hSwap
    rw [hSwap, freeTorusHeatKernel_symm]

open private openRootTrialArm openRootTestedArmWeight openRootTestedArmWeight_le_one
  measurable_openRootTestedArmWeight
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
variable (fill : s.FreezeArm)

/-- The actual unary arm contribution before the common phase-zero
exclusion mask. -/
def warmTransportRootArmKernel (z : Z) (d : Fin 2) (x : Torus b.side) : ℝ≥0∞ :=
  s.openRootOneArmHeat t x x z (t.root, d) *
    s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors t.frozen fill (rootArm d) z univ

theorem warmTransportRootArmKernel_le_free (z : Z) (d : Fin 2) (x : Torus b.side) :
    s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z d x ≤
      freeTorusHeatKernel b.side s.armDuration.val (anchor d z) x := by
  let κ := openRootTrialArm s t.root x x t.frozen (rootArm d)
  let _ : IsMarkovKernel κ := by
    unfold κ openRootTrialArm
    infer_instance
  have hMass : s.openRootTestedArmKernel t.root v x x r reg clearance cap visitors t.frozen fill
      (rootArm d) z univ ≤ 1 := by
    have hw : Measurable (Function.uncurry (Function.curry
        (openRootTestedArmWeight s t.root v x x r reg clearance cap visitors t.frozen fill (rootArm d)))) := by
      simpa only [Function.uncurry_curry] using
        measurable_openRootTestedArmWeight s t.root v x x r reg clearance cap visitors
          t.frozen fill (rootArm d)
    rw [openRootTestedArmKernel, Kernel.withDensity_apply _ hw, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ : s.FreezeArm, (1 : ℝ≥0∞) ∂κ z :=
        lintegral_mono fun p ↦ openRootTestedArmWeight_le_one s t.root v x x r reg clearance
          cap visitors t.frozen fill (rootArm d) (z, p)
      _ = _ := by simp
  rw [warmTransportRootArmKernel, s.openRootOneArmHeat_eq_anchorHeat t z d x]
  exact mul_le_of_le_one_right bot_le hMass

/-- On a fixed whole-period assignment the diagonal is the common
coefficient times the two tested arms with their shared clearance mask. -/
theorem openRootPositiveBranchWeight_eq_warmTransportPair (q : ℝ) (z : Z)
    (x : Torus b.side) :
    s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z =
      s.openRootCommonPositiveWeight t v r reg clearance cap visitors fill q z *
        {x | s.openRootEndpointClearance t clearance z x}.indicator
          (fun y ↦ s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z 0 y *
            s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z 1 y) x := by
  rw [s.openRootPositiveBranchWeight_eq_common_mul_endpointFactors]
  by_cases h : s.openRootEndpointClearance t clearance z x
  · have hx : x ∈ {x | s.openRootEndpointClearance t clearance z x} := h
    simp only [openRootEndpointFactor, ite_eq_left h, indicator_of_mem hx,
      warmTransportRootArmKernel]
  · have hx : x ∉ {x | s.openRootEndpointClearance t clearance z x} := h
    simp only [openRootEndpointFactor, ite_eq_right h, indicator_of_notMem hx, mul_zero]

/-- The unnormalized physical endpoint pair on the actual root-removed
whole-period record has the two-arm heat convolution as a majorant. -/
theorem warmTransportRootPair_lintegral_le_heatKernel (z : Z) :
    (∫⁻ x, {x | s.openRootEndpointClearance t clearance z x}.indicator
      (fun y ↦ s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z 0 y *
        s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z 1 y) x) ≤
      freeTorusHeatKernel b.side (s.armDuration.val + s.armDuration.val)
        (anchor 0 z) (anchor 1 z) :=
  warmTransportEndpointPair_lintegral_le_heatKernel b.side s.armDuration.property
    s.armDuration.property _ _ _ _ _
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z 0)
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z 1)

end OpenArmWholePeriodStitch
end
end BoseEinstein

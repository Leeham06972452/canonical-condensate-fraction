import BoseEinstein.OpenArmWholePeriodOpenUnaryQuality
import BoseEinstein.DeletionTransportLiftedDirectContribution

/-! The direct centered winding in an actual reopened unary law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private measurable_openRootAllowed from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ)
variable (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "R" => RemainingArm F
local notation "T" => s.armDuration.val
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "allowed" => OpenArmLocalVertexFreezeGeometry.allowedArms geom Finset.univ F ends fill
local notation "pin" => s.openRootAcceptedPins t x y
local notation "unary" => s.openRootFreezeUnaryDensity t.root v x F

set_option maxHeartbeats 1200000 in
/-- A positive reopened unary arm retains half of its original pinned law
if enough direct Euclidean bridge mass passes quality and has unit physical
unary weight. The winding comparison uses the full 6r pin support. -/
theorem openRootTestedArm_half_le_of_centered_good
    (z : Z) (j : R) (hNZ : tested j z univ ≠ 0)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hr : 0 ≤ r)
    (hWidth : u ^ (1 / 4 : ℝ) ≤ T)
    (hCoarse : 6 * r * u ^ (1 / 4 : ℝ) ≤ T * (u ^ (1 / 16 : ℝ) / 20))
    (hFine : 6 * r * u ^ (7 / 4 : ℝ) ≤ T * (u ^ (4 / 5 : ℝ) / 2))
    (hRoom : 6 * r ≤ b.side.val / 4)
    (period : ℝ) (Q : Set OAI.HardSphere.Bridge.Noise) (hQ : MeasurableSet Q) :
    let a := localTorusPositionLift b.side ((pin z j).1 0)
    let a' := deletionTerminalArmEnd b.side a ((pin z j).2 0)
    Q ⊆ deletionArmGood T period a a' r u (confinementRange v) →
    (∀ β ∈ Q, unary j (z, s.freezeArmIndex j.val, a, a', β) = 1) →
    ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side T) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
      OAI.HardSphere.Bridge.law Q →
    (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ := by
  intro a a' hGood hUnary hWinding
  let x' := (pin z j).2 0
  let w := (allowed z j).indicator (fun p ↦ unary j (z, p))
  have hS : MeasurableSet (allowed z j) := measurable_prodMk_left (x := z)
    (measurable_openRootAllowed s t.root x y r u clearance cap visitors F fill j)
  have hw : Measurable w := ((s.measurable_openRootFreezeUnaryDensity t.root v x F j).comp
    measurable_prodMk_left).indicator hS
  have ha : deletionTerminalArmAnchor b.side a = (pin z j).1 0 :=
    localTorusPositionProject_lift b.side _
  have ha' : localTorusPositionProject b.side a' = x' := deletionTerminalArmEnd_projects b.side a x'
  let d := torusLocalPosition b.side ((pin z j).1 0) x'
  have hNorm : ‖d‖ ≤ 6 * r := by
    rw [show ‖d‖ = torusDistance b.side ((pin z j).1 0) x' from norm_torusLocalPosition _ _ _]
    exact s.openRootAcceptedPins_dist_le_of_tested_ne_zero t v x y r u clearance cap visitors fill z j hNZ
  have hQuarter (i : Fin 3) : |d i| ≤ b.side.val / 4 :=
    (abs_position_apply_le_norm d i).trans (hNorm.trans hRoom)
  have hProj (i : Fin 3) : (d i : AddCircle b.side.val) = x' i - (pin z j).1 0 i := by
    exact eq_sub_iff_add_eq.mpr
      (congrFun (torusProjectLocalPosition_torusLocalPosition b.side ((pin z j).1 0) x') i)
  have hFree := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding b.side s.armDuration.property
    ((pin z j).1 0) x' (fun i ↦ d i) hProj hQuarter
  have hQMass : OAI.HardSphere.Bridge.law Q ≤
      ∫⁻ β, w (s.freezeArmIndex j.val, a, a', β) ∂OAI.HardSphere.Bridge.law := by
    rw [← setLIntegral_one]
    calc
      _ = ∫⁻ β, Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) β ∂OAI.HardSphere.Bridge.law :=
        (lintegral_indicator hQ _).symm
      _ ≤ _ := by
        apply lintegral_mono
        intro β
        by_cases hβ : β ∈ Q
        · have hβAllowed := s.openRootAllowed_of_centered_deletionArmGood t v x y r u clearance
            cap visitors fill z j hNZ hu hu₁ hr hWidth hCoarse hFine β (hGood hβ)
          change Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) β ≤ w (s.freezeArmIndex j.val, a, a', β)
          rw [indicator_of_mem hβ, show w (s.freezeArmIndex j.val, a, a', β) = 1 by
            rw [show w (s.freezeArmIndex j.val, a, a', β) = _ from indicator_of_mem hβAllowed _,
              hUnary β hβ]]
        · rw [indicator_of_notMem hβ]
          exact bot_le
  have hRef : s.openRootFreezeArmKernel t.root x y j.val z.1 =
      openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property (pin z j) := rfl
  have hTestMass : tested j z univ =
      ∫⁻ p, w p ∂openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property (pin z j) := by
    rw [s.openRootTestedArmKernel_apply, hRef, ← withDensity_indicator hS, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hDirect := openArmTaggedLiftedPinnedKernel_directContribution_le (s.freezeArmIndex j.val) b.side
    s.armDuration.property (pin z j) a' ha' hw
  rw [← hTestMass] at hDirect
  have hDx : (fun i ↦ a' i - a i) = fun i ↦ d i := by rw [deletionTerminalArmEnd_sub, ha]
  change deletionArmDirectGaussian T (fun i ↦ a' i - a i) *
    (∫⁻ β, w (s.freezeArmIndex j.val, a, a', β) ∂OAI.HardSphere.Bridge.law) ≤ _ at hDirect
  rw [hDx] at hDirect
  let G := freeTorusHeatKernel b.side T ((pin z j).1 0) x'
  have hMass : G * (2 : ℝ≥0∞)⁻¹ ≤ G * tested j z univ := by
    calc
      _ ≤ (deletionArmDirectGaussian T (fun i ↦ d i) *
            ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side T) ^ 3)) * (2 : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right hFree bot_le
      _ ≤ deletionArmDirectGaussian T (fun i ↦ d i) * OAI.HardSphere.Bridge.law Q := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hWinding bot_le
      _ ≤ _ := (mul_le_mul_of_nonneg_left hQMass bot_le).trans hDirect
  have hPos : G ≠ 0 := by
    have h := (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ s.armDuration.property (pin z j)).1
    exact (by simpa only [G, x', bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one] using h : 0 < G).ne'
  have hTop : G ≠ ∞ := freeTorusHeatKernel_ne_top b.side s.armDuration.property _ _
  have h := mul_le_mul_of_nonneg_left hMass (show 0 ≤ G⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hPos hTop, one_mul] using h

end
end BoseEinstein.OpenArmWholePeriodStitch

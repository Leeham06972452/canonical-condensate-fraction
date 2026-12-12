import BoseEinstein.DeletionTransportSubperiodObservedReach
import BoseEinstein.DeletionTransportSupportedSplitAlmostSure
import BoseEinstein.DeletionTransportSupportedSplitPairMeans
import BoseEinstein.DeletionTransportSupportedSplitStaticTests

/-! # The positive split branch from the physical observed bath -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1600000 in
/-- On the actual common frozen reference, the recorded surviving arms
and the observed visitor paths supply the deficit bounds for the
positive split branch. The remaining conditions are numerical scale
and loss bounds shared by the entire reference. -/
theorem exists_subperiodSplitDeficitBoundAE_of_observedBath :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (b : Box) (root : Fin b.particles) (v : Interaction) {l r : ℝ} (_hl : 0 < l) (hr : 0 < r)
      (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
      (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
      (fill : SubperiodSplitArm b) (hRoot : root ∉ F) (x y : Torus b.side)
      {period timeScale ε : ℝ},
      0 < timeScale → r ≤ timeScale * radius ^ 2 → 2 * r < period →
      confinementRange v ≤ radius →
      2 * (31 * radius) ≤ b.side.val / 2 →
      10 * radius + subperiodObservedFrozenBound r regularity radius ≤ b.side.val / 2 →
      0 < regularity → regularity ≤ 1 → 2 * regularity ^ (1 / 4 : ℝ) < r →
      6 * radius * regularity ^ (1 / 4 : ℝ) ≤ r * (regularity ^ (1 / 16 : ℝ) / 20) →
      6 * radius * regularity ^ (7 / 4 : ℝ) ≤ r * (regularity ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ regularity ^ (4 / 5 : ℝ) →
      confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance / 2 →
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
        1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss r regularity +
          DeletionArmBathGeometry.bathLoss r visitorCap regularity) →
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) ≤ ε →
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x y := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_deletionSubperiodArmQuality_loss
  refine ⟨c, M, hc, hM, ?_⟩
  intro b root v l r hl hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot x y
    period timeScale ε hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer
    hDrift₁ hDrift₂ hRange hSep hBudget hSmall
  let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
  have hRad : 0 ≤ radius := (confinementRange_pos v).le.trans hRangeChart
  have hQuarter : 6 * radius ≤ b.side.val / 4 := by linarith only [hRad, hBox]
  have hSep' : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance := by
    have hPos : 0 < confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) :=
      add_pos_of_pos_of_nonneg (confinementRange_pos v) (by positivity)
    linarith only [hSep, hPos]
  have hPins := subperiodSplitObservedFrozenPins_reference_ae b root l hr τ σ F radius regularity clearance
    anchorCap visitorCap x y
  rw [subperiodSplitFrozenReference_eq b root l hr τ σ F hl hRoot x y 0 0] at hPins
  unfold SubperiodSplitDeficitBoundAE
  filter_upwards [hPins] with z hz hBase e he
  refine (subperiodSplitSupportedPairMean_le_dilute b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x y z hBase hBox hu hu₁ hBuffer hRange hSep' e he ?_).trans hSmall
  intro i
  let j : RemainingArm F := i.val
  let pin := subperiodSplitArmPins b root τ σ x y j.val z.1
  let a := localTorusPositionLift b.side (pin.1 0)
  let endLift := deletionTerminalArmEnd b.side a (pin.2 0)
  have hStatic := subperiodSplitPositiveBranchBase_staticTests b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x y z hBase j
  have hEnd : pin.2 0 = D.markPosition z.1 j.val.1 j.val.2 := by
    unfold pin
    rw [subperiodSplitArmPins_eq_observed]
    rfl
  have hChord : openArmLiftedNorm (endLift - a) ≤ 6 * radius := by
    rw [openArmLiftedNorm_terminalChart_sub, localTorusPositionProject_lift]
    exact subperiodRetainedStaticTests_reach D F baseline fill z j pin hEnd hStatic
  have hQ := hQuality hr (le_rfl (a := r)) hu hu₁ hRad hScale hTime
    (show r < period by linarith only [hr, hPeriod]) a endLift hChord (confinementRange v)
  obtain ⟨shift, hShift, hLift⟩ := exists_subperiodLocalFrozenBath_shift_of_staticTests D τ σ F
    baseline fill z j pin hr hu hStatic
  have hGap := subperiodLocalFrozenBath_pinGap_of_staticTests D τ σ F baseline fill z j pin hEnd hz hStatic
  obtain ⟨G, hG⟩ := exists_subperiodLocalArmBathCertificate D v τ σ F baseline fill z j pin hr hPeriod
    hu hu₁ hRad hBuffer hDrift₁ hDrift₂ hRange hSep hRoom shift hShift hLift
    (fun f p ↦ (hGap f p).le) hStatic hQ
  exact subperiodSplitTestedArmMeasure_half_le_of_observedEnd b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill root x y z j G hG (Set.mem_singleton _) hRangeChart
    hQuarter (fraction := ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹)
    hBudget le_rfl

/-- The physical observed deficit bounds give the original split marginal
after forgetting the positive selection. -/
theorem exists_map_forget_subperiodSplitPositiveBranchMeasure_of_observedBath :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (b : Box) (root : Fin b.particles) (v : Interaction) {l r : ℝ} (_hl : 0 < l) (hr : 0 < r)
      (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
      (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
      (fill : SubperiodSplitArm b) (hRoot : root ∉ F) (x y : Torus b.side)
      {period timeScale ε q : ℝ},
      0 < timeScale → r ≤ timeScale * radius ^ 2 → 2 * r < period →
      confinementRange v ≤ radius →
      2 * (31 * radius) ≤ b.side.val / 2 →
      10 * radius + subperiodObservedFrozenBound r regularity radius ≤ b.side.val / 2 →
      0 < regularity → regularity ≤ 1 → 2 * regularity ^ (1 / 4 : ℝ) < r →
      6 * radius * regularity ^ (1 / 4 : ℝ) ≤ r * (regularity ^ (1 / 16 : ℝ) / 20) →
      6 * radius * regularity ^ (7 / 4 : ℝ) ≤ r * (regularity ^ (4 / 5 : ℝ) / 2) →
      confinementRange v ≤ regularity ^ (4 / 5 : ℝ) →
      confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < clearance / 2 →
      ENNReal.ofReal ((1 + deletionTerminalWindingRemainder b.side r) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
        1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss r regularity +
          DeletionArmBathGeometry.bathLoss r visitorCap regularity) →
      0 < ε → 0 < q → q ≤ 1 / 2 → ε ≤ q ^ (4 * (anchorCap + 1)) →
      2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 →
      (2 * (r + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) ≤ ε →
      let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
      (subperiodSplitPositiveBranchMeasure b root v l hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill hRoot q x y).map Prod.snd =
        (subperiodSplitSliceLaw b v l hr root τ σ x y (D.dynamicGeometry baseline)
          Finset.univ F fill).map Prod.fst := by
  obtain ⟨c, M, hc, hM, hObserved⟩ := exists_subperiodSplitDeficitBoundAE_of_observedBath
  refine ⟨c, M, hc, hM, ?_⟩
  intro b root v l r hl hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot x y
    period timeScale ε q hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer
    hDrift₁ hDrift₂ hRange hSep hBudget hε hq hq₁ hExp hqSmall hSmall D
  exact SubperiodSplitDeficitBoundAE.projects b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hl hRoot x y hRangeChart ((confinementRange_pos v).le.trans hRangeChart)
    hε hq hq₁ hExp hqSmall
    (hObserved b root v hl hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot x y
      hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer hDrift₁ hDrift₂ hRange hSep hBudget hSmall)

end
end BoseEinstein

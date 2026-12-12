import BoseEinstein.CanonicalSubperiodTerminalRectangle
import BoseEinstein.DeletionTransportSupportedSplitObservedBath

/-! # Canonical open-kernel domination from the observed split bath -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The actual split bath gives the crossed marginals required by the
open-kernel affinity bound at every pair of endpoints. -/
theorem exists_canonicalSubperiodRecordedAffinity_le_openCycleKernel_of_observedBath :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
    ∀ (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ}
      (_hl : 0 < l) (hr : 0 < r) (_ht : l + r = T.val⁻¹ / 2)
      (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
      (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
      (fill : SubperiodSplitArm b) {period timeScale ε q : ℝ},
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
      ∀ x y : Torus b.side,
        canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
          baseline fill T q x y ≤ canonicalOpenCycleKernel b v T x y := by
  obtain ⟨c, M, hc, hM, hObserved⟩ := exists_map_forget_subperiodSplitPositiveBranchMeasure_of_observedBath
  refine ⟨c, M, hc, hM, ?_⟩
  intro b v T l r hl hr ht radius regularity clearance anchorCap visitorCap baseline fill period timeScale ε q
    hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer hDrift₁ hDrift₂ hRange hSep hBudget
    hε hq hq₁ hExp hqSmall hSmall x y
  apply canonicalSubperiodRecordedAffinity_le_openCycleKernel_of_marginals b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl ht x y q
  intro root F hRoot τ σ t t' _
  exact hObserved b root v hl hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill hRoot t t'
    hScale hTime hPeriod hRangeChart hBox hRoom hu hu₁ hBuffer hDrift₁ hDrift₂ hRange hSep hBudget
    hε hq hq₁ hExp hqSmall hSmall

end
end BoseEinstein

import BoseEinstein.WarmInclusiveDiameterFreeEnvelope
import BoseEinstein.CanonicalShiftedRemovalActivity

/-! # Exact chemical-potential charge of the removed diameter windows -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped ENNReal

noncomputable section

/-- The shifted canonical bath moment can be used for the true diameter
coefficient, with the full charge of the actual removed legs restored. -/
theorem lintegral_wholePeriodDiameterCoefficient_le_shifted_exp_cost
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {Q k : ℕ} (hPQ : halfPieces k ≤ Q) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) (hN : n * halfPieces k ≤ b.particles)
    (ψ : Torus b.side → ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x) (μ cost : ℝ) :
    let d := n * halfPieces k
    let B := b.withParticles (b.particles - d)
    let K := wholePeriodCenteredPinMass b.side T k A R α
    0 < interactionPartitionFunction B v T →
    (∀ x, (∫⁻ y, K x y) ≤ ENNReal.ofReal (ψ x / 2)) →
    (∀ y, (∫⁻ x, K x y) ≤ ENNReal.ofReal (ψ y / 2)) →
    ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ d) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (cutFieldSum B ψ x)) ∂canonicalCutLaw B v T) ≤
      ENNReal.ofReal (Real.exp cost) →
    (∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * d + cost - (n : ℝ) * Real.log 2)) := by
  intro d B K hBath hRow hCol hCut
  let charge := T.val⁻¹ * μ * d
  have hRatio : ENNReal.ofReal (interactionPartitionFunction B v T) /
      ENNReal.ofReal (interactionPartitionFunction b v T) =
      ENNReal.ofReal (Real.exp charge) * ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ d) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), canonicalShiftedRemovalActivity,
      ← ENNReal.ofReal_div_of_pos hZ]
    rw [show -T.val⁻¹ * μ * (d : ℝ) = -charge by dsimp [charge]; ring]
    change _ = ENNReal.ofReal (Real.exp charge *
      (Real.exp (-charge) * (interactionPartitionFunction B v T / interactionPartitionFunction b v T)))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine lintegral_wholePeriodDiameterCoefficient_le_exp_cost b v T hZ hA hPQ R α n hN
    ψ hψ hψ₀ (charge + cost) hBath hRow hCol ?_
  rw [hRatio, mul_assoc, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul' le_rfl hCut

end
end BoseEinstein

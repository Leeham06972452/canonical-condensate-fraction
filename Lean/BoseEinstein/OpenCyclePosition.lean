import BoseEinstein.OpenCycleRatio
import BoseEinstein.OpenCyclePositionBath

/-!
# Canonical spatial kernel and its partition-ratio bound
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Nat

noncomputable section

set_option maxHeartbeats 650000

/-- The position-space kernel obtained by leaving a single particle open in the canonical heat trace. -/
def canonicalOpenCycleKernel (b : Box) (v : Interaction) (T : Temperature) (x y : Torus b.side) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
    ∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
      openRootDensity b v (T.val⁻¹ / 2) root σ x y

/-- The pointwise bound on the canonical open-path kernel preserves the free heat kernel at each cycle length. -/
theorem canonicalOpenCycleKernel_le_heatSum (b : Box) (v : Interaction) (T : Temperature)
    (hN : 0 < b.particles) (x y : Torus b.side) :
    canonicalOpenCycleKernel b v T x y ≤
      ∑ k : Fin b.particles, ENNReal.ofReal
        (interactionPartitionFunction (b.withParticles (b.particles - (k.val + 1))) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) *
        freeTorusHeatKernel b.side ((k.val + 1 : ℕ) * T.val⁻¹) x y := by
  let N := b.particles
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let S (k : Fin N) := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (N - (k.val + 1))) v T)
  let H (k : Fin N) := freeTorusHeatKernel b.side ((k.val + 1 : ℕ) * T.val⁻¹) x y
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let W := (N.factorial : ℝ≥0∞)
  let A := (N.pred.factorial : ℝ≥0∞)
  have hW : (N : ℝ≥0∞) * A = W := by
    have h := Nat.factorial_succ N.pred
    rw [show N.pred + 1 = N from Nat.succ_pred_eq_of_pos hN] at h
    change (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞)
    exact_mod_cast h.symm
  have hW₀ : W ≠ 0 := by
    change (N.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast (Nat.factorial_pos N).ne'
  have hWt : W ≠ ∞ := ENNReal.natCast_ne_top _
  have hTime : 2 * t = T.val⁻¹ := by dsimp only [t]; ring
  have hLength (root : Fin N) (k : Fin N) :
      (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k.val + 1},
        openRootDensity b v t root σ.val x y) ≤ A * (S k * H k) :=
    sum_rootedCycle_at_length_le b v T root k.val k.isLt (fun σ ↦ openRootDensity b v t root σ x y) (H k)
      (fun σ e hr τ hb hc ↦ by
        simpa only [hTime, H] using openRootDensity_le_bath b v ht root σ e hr τ hb hc x y)
  change Z⁻¹ * W⁻¹ * (∑ root : Fin N, ∑ σ : Equiv.Perm (Fin N), openRootDensity b v t root σ x y) ≤
    ∑ k, S k / Z * H k
  calc
    _ ≤ Z⁻¹ * W⁻¹ * ∑ _root : Fin N, ∑ k : Fin N, A * (S k * H k) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply Finset.sum_le_sum
      intro root _
      rw [sum_rootedPermutations_by_length root]
      exact Finset.sum_le_sum (fun k _ ↦ hLength root k)
    _ = Z⁻¹ * ∑ k : Fin N, S k * H k := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      calc
        _ = (Z⁻¹ * (W⁻¹ * ((N : ℝ≥0∞) * A))) * ∑ k : Fin N, S k * H k := by ac_rfl
        _ = _ := by rw [hW, ENNReal.inv_mul_cancel hW₀ hWt, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ ↦ by rw [div_eq_mul_inv]; ac_rfl)

end
end BoseEinstein

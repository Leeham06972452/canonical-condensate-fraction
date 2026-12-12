import BoseEinstein.NormalCycleRatios
import BoseEinstein.OpenCyclePosition
import BoseEinstein.CycleHeatDecay

/-!
# Spatial decay under geometric deletion ratios

The spatial upper bound keeps the heat kernel at each length.
Summing the exponential image estimate gives constants independent
of particle number and side length under the stated ratio bound.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Geometrically decaying physical deletion ratios imply exponential decay of the canonical open-path kernel. -/
theorem canonicalOpenCycleKernel_le_exp_of_partitionRatios (v : Interaction) (T : Temperature)
    {C₀ z : ℝ} (hC₀ : 0 ≤ C₀) (hz : 0 < z) (hz₁ : z < 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (b : Box), 1 ≤ b.side.val → 0 < b.particles → 0 < interactionPartitionFunction b v T →
        (∀ k ≤ b.particles, interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
          interactionPartitionFunction b v T ≤ C₀ * z ^ k) →
        ∀ x y : Torus b.side,
          canonicalOpenCycleKernel b v T x y ≤ ENNReal.ofReal (C * Real.exp (-c * torusDistance b.side x y)) := by
  obtain ⟨A, c, q, hA, hc, hq, hq₁, hHeat⟩ := exists_cycleHeat_exponential_envelope
    (inv_pos.mpr T.property) hz hz₁
  refine ⟨C₀ * A * (1 - q)⁻¹, c, by positivity, hc, ?_⟩
  intro b hL hN hZ hratio x y
  let N := b.particles
  let Z := interactionPartitionFunction b v T
  let R (k : Fin N) := interactionPartitionFunction (b.withParticles (N - (k.val + 1))) v T / Z
  let G (k : Fin N) := freeTorusHeatKernel b.side ((k.val + 1 : ℕ) * T.val⁻¹) x y
  let D := Real.exp (-c * torusDistance b.side x y)
  have hGeom := hasSum_geometric_of_lt_one hq.le hq₁
  have hSum : (∑ k : Fin N, q ^ (k.val + 1)) ≤ (1 - q)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ q ^ (k + 1)), ← hGeom.tsum_eq]
    calc
      _ ≤ ∑ k ∈ Finset.range N, q ^ k := Finset.sum_le_sum (fun k _ ↦ by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq₁.le)
      _ ≤ _ := hGeom.summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg hq.le k)
  calc
    _ ≤ ∑ k : Fin N, ENNReal.ofReal (R k) * G k := by
      simpa only [R, G, Z, ENNReal.ofReal_div_of_pos hZ] using canonicalOpenCycleKernel_le_heatSum b v T hN x y
    _ ≤ ∑ k : Fin N, ENNReal.ofReal (C₀ * z ^ (k.val + 1)) * G k :=
      Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hratio (k.val + 1) k.isLt)) zero_le)
    _ ≤ ∑ k : Fin N, ENNReal.ofReal (C₀ * (A * q ^ (k.val + 1) * D)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [ENNReal.ofReal_mul hC₀, ENNReal.ofReal_mul hC₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hHeat b.side hL _ (Nat.zero_lt_succ _) x y) zero_le
    _ = ENNReal.ofReal (C₀ * A * (∑ k : Fin N, q ^ (k.val + 1)) * D) := by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun k _ ↦ mul_nonneg hC₀ (mul_nonneg (mul_nonneg hA.le (pow_nonneg hq.le _)) (Real.exp_nonneg _))),
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSum (mul_nonneg hC₀ hA.le)) (Real.exp_nonneg _))

end
end BoseEinstein

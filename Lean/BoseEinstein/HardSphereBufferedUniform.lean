import BoseEinstein.HardSphereBufferedTrace
import BoseEinstein.HardSpherePartitionRatioLower

/-!
# A uniform bound on the dilute hard-sphere buffer trace
-/

namespace BoseEinstein

open scoped InnerProductSpace

/-- The three-quarter-period buffer trace is bounded by a constant to
the power of the number of marked paths throughout the dilute interval. -/
theorem exists_uniform_hardSphereBufferedTrace_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → ∀ (hL : 1 ≤ b.side.val)
      (m k : ℕ) (x y : Fin k → Torus b.side), ((m + k : ℕ) : ℝ) ≤ D * b.volume →
      let A := b.withParticles m
      let B := b.withParticles (m + k)
      let ZB := partitionFunction (hardSphereEigenenergy B a) T
      let ht : 0 < T.val⁻¹ / 8 := div_pos (inv_pos.2 T.property) (by norm_num)
      let Dx := hardSphereHeatAnnihilationProduct b a.val m ht hL k x
      let Dy := hardSphereHeatAnnihilationProduct b a.val m ht hL k y
      ‖∑' p, bufferedSpectralEntry (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val)
        (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
        (boltzmannWeight (hardSphereEigenenergy A a) T)
        (boltzmannWeight (hardSphereEigenenergy B a) T) Dx Dy (3 / 4) p‖ / ZB ≤ C ^ k := by
  obtain ⟨M, hM, hTrace⟩ := exists_uniform_hardSphereBufferedTrace_div_partition_le a T
  obtain ⟨Q, hQ, hRatio⟩ := exists_hardSphere_removed_partitionRatio_le a T hD hDilute
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨M * Q, mul_pos hM hQ₀, fun b hSide hL m k x y hN ↦ ?_⟩
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let ZA := partitionFunction (hardSphereEigenenergy A a) T
  let ZB := partitionFunction (hardSphereEigenenergy B a) T
  have hA : 0 < ZA := hardSpherePartitionFunction_pos_of_dilute_density A a T hDilute hSide
    ((Nat.cast_le.mpr (Nat.le_add_right m k)).trans hN)
  have hB : 0 < ZB := hardSpherePartitionFunction_pos_of_dilute_density B a T hDilute hSide hN
  have hBound := hTrace b (by linarith [a.property]) hL m k x y hA hB
  refine hBound.trans ?_
  have hR : ZA / ZB ≤ Q ^ k := hRatio b m k hSide hN
  have hRpow : (ZA / ZB) ^ (3 / 4 : ℝ) ≤ Q ^ k :=
    (Real.rpow_le_rpow (div_nonneg hA.le hB.le) hR (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hQ) (by norm_num))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hRpow (pow_nonneg hM.le _)

end BoseEinstein

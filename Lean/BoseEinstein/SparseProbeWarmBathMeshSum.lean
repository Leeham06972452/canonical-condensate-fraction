import BoseEinstein.SparseProbeWarmBathEvenMesh

/-! Summing the cubic contact estimate over the actual warm bath clock. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MarkedSegment MeasureTheory
open scoped ENNReal

open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The two replacement arms contain at most `4*l/u^2` bins in total.
A cubic contact bound on each bin and each relative anchor cell yields
a loss of order `u*l` times the number of relative cells. -/
theorem sparseWholePeriod_bulkBathMeshSum_le {C : Type*} [Fintype C] {u : ℝ}
    (hu : 0 < u) (ht : 4 * u ^ 2 ≤ s.halfTime.val) (B : ℝ≥0∞)
    (loss : SparseWarmPiece s → Fin (sparseProbeWarmBathEvenMesh u s.halfTime.val) → C → ℝ≥0∞)
    (hLoss : ∀ a j c, loss a j c ≤ ENNReal.ofReal (u ^ 3) * B) :
    (∑ a, ∑ j, ∑ c, loss a j c) ≤
      (Fintype.card C : ℝ≥0∞) * (ENNReal.ofReal (4 * u * s.armDuration.val) * B) := by
  let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
  let n := halfPieces k
  have hCount : Fintype.card (SparseWarmPiece s) = 2 * n := by
    simp only [SparseWarmPiece, Fintype.card_prod, Fintype.card_fin, s.pieceCount, n]
  obtain ⟨_, _, hm⟩ := sparseProbeWarmBathEvenMesh_bounds hu ht
  change (m : ℝ) ≤ 2 * s.halfTime.val / u ^ 2 at hm
  have hReal : ((2 * n * m : ℕ) : ℝ) * u ^ 3 ≤ 4 * u * s.armDuration.val := by
    rw [s.armDuration_val]
    push_cast
    have h := (le_div_iff₀ (sq_pos_of_pos hu)).mp hm
    calc
      2 * (n : ℝ) * (m : ℝ) * u ^ 3 = (2 * (n : ℝ) * u) * ((m : ℝ) * u ^ 2) := by ring
      _ ≤ (2 * (n : ℝ) * u) * (2 * s.halfTime.val) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by unfold n; ring
  have hScale : ((2 * n * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (u ^ 3) ≤
      ENNReal.ofReal (4 * u * s.armDuration.val) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hReal
  calc
    _ ≤ ∑ _a : SparseWarmPiece s, ∑ _j : Fin m, ∑ _c : C, ENNReal.ofReal (u ^ 3) * B :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun c _ ↦ hLoss a j c
    _ = (Fintype.card C : ℝ≥0∞) * (((2 * n * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (u ^ 3) * B) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCount, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hScale le_rfl)

end
end BoseEinstein.OpenArmWholePeriodStitch

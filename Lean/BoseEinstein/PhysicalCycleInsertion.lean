import BoseEinstein.FiniteCycleInsertion
import BoseEinstein.CycleInsertionAcceptance
import BoseEinstein.CycleReturnUnits
import BoseEinstein.ZeroWindingCycle

/-!
# The physical finite-volume cycle insertion inequality

Summing the separated zero-winding weights yields the short-cycle renewal
inequality for the physical canonical partition functions.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 650000 in
/-- A common lower bound on acceptance yields the truncated insertion
inequality in the density units. The index `n` denotes length `n+1`. -/
theorem partition_cycle_insertion_le {ρ : ℝ} (hρ : 0 < ρ)
    (b : Box) (v : Interaction) (T : Temperature) (hN : 0 < b.particles)
    (hZ : ∀ m ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles m) v T)
    (M : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hA : ∀ n < min b.particles M,
      ENNReal.ofReal q ≤ cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n)) :
    (∑ n ∈ Finset.range (min b.particles M),
      (q * idealCycleCoefficient (scaledInverseTemperature ρ T) n) *
        interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) ≤
      (b.particles : ℝ) / (scaledBox hρ b).volume * interactionPartitionFunction b v T := by
  let N := b.particles
  let Z (m : ℕ) := interactionPartitionFunction (b.withParticles m) v T
  let V := (scaledBox hρ b).volume
  let β := scaledInverseTemperature ρ T
  let a (n : ℕ) := q * idealCycleCoefficient β n
  let w (n : ℕ) := if n < M then ENNReal.ofReal (V * (a n * Z (N - (n + 1)))) else 0
  let root : Fin N := ⟨0, hN⟩
  have hV : 0 < V := (scaledBox hρ b).volume_pos
  have hβ : 0 < β := scaledInverseTemperature_pos hρ T
  have hb : b.withParticles N = b := by cases b; rfl
  have hZN : 0 < interactionPartitionFunction b v T := hb ▸ hZ N le_rfl
  have hw (n : Fin N) : (b.particles.pred.factorial : ℝ≥0∞) * w n.val ≤
      ∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n.val + 1},
        fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val univ := by
    by_cases hn : n.val < M
    · let m := N - (n.val + 1)
      let t := T.val⁻¹ / 2
      let d := V * idealCycleCoefficient β n.val
      have hd : 0 < d := mul_pos hV (idealCycleCoefficient_pos hβ _)
      have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
      have hZm : 0 < Z m := hZ m (Nat.sub_le _ _)
      have hν : ENNReal.ofReal (euclideanCycleReturnWeight b T (n.val + 1)) •
            zeroWindingCycleLaw b t (Nat.succ_pos n.val) ≤
          freePermutationLoopMeasure (b.withParticles (n.val + 1)) t (finRotate (n.val + 1)) :=
        zeroWindingCycleLaw_le_freePermutationLoopMeasure b ht (Nat.succ_pos n.val)
      have hL := cycleInsertion_at_length b v T root n.val n.isLt hZm
        (ENNReal.ofReal (euclideanCycleReturnWeight b T (n.val + 1)))
        (zeroWindingCycleLaw b t (Nat.succ_pos n.val)) hν
        (measurableSet_separatedBathAndCycle b v t m (n.val + 1))
        (fun σ e _ τ hBath hCycle p hp ↦
          (mem_separatedBathAndCycle_iff_separatedLoopInsertion b v t e σ τ
            hBath hCycle p.1 p.2).mp hp)
      change (b.particles.pred.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (euclideanCycleReturnWeight b T (n.val + 1)) * ENNReal.ofReal (Z m) *
          cycleInsertionAcceptance b v T m (Nat.succ_pos n.val)) ≤ _ at hL
      rw [euclideanCycleReturnWeight_eq_scaledIdeal hρ] at hL
      refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hL
      have hW : w n.val = ENNReal.ofReal d * ENNReal.ofReal (Z m) * ENNReal.ofReal q := by
        dsimp only [w]
        rw [ite_eq_left hn, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (mul_nonneg hd.le hZm.le)]
        apply congrArg ENNReal.ofReal
        dsimp only [m, d, a]
        ring
      rw [hW]
      exact mul_le_mul_of_nonneg_left (hA n.val (lt_min n.isLt hn)) zero_le
    · dsimp only [w]
      rw [ite_eq_right hn, mul_zero]
      exact zero_le
  have hBound := cycleInsertion_sum_le b v T hZN root (fun n ↦ w n.val) hw
  have hRange : (Finset.range N).filter (fun n ↦ n < M) = Finset.range (min N M) := by
    ext n
    simp [lt_min_iff]
  have hSum :
      (∑ n : Fin N, w n.val) = ENNReal.ofReal
        (V * ∑ n ∈ Finset.range (min N M), a n * Z (N - (n + 1))) := by
    rw [Fin.sum_univ_eq_sum_range w]
    unfold w
    rw [← Finset.sum_filter, hRange, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    intro n _
    exact mul_nonneg hV.le (mul_nonneg (mul_nonneg hq (idealCycleCoefficient_pos hβ _).le)
      (hZ _ (Nat.sub_le _ _)).le)
  rw [hSum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hBound
  have hReal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg N) hZN.le)).mp hBound
  change (∑ n ∈ Finset.range (min N M), a n * Z (N - (n + 1))) ≤
    (N : ℝ) / V * interactionPartitionFunction b v T
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hV).mpr hReal

end
end BoseEinstein

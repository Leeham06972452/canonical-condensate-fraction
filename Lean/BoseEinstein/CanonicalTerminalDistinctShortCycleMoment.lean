import BoseEinstein.CanonicalTerminalDistinctCycleMoment

/-! # The distinct short-cycle second moment for the canonical loop law -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The ordered pairs of phase-zero vertices in the terminal region on
distinct cycles of length at most the cutoff. -/
def canonicalTerminalDistinctShortCyclePairs (b : Box) (A : Set (Torus b.side)) (P : ℕ)
    (p : CanonicalLoopSample b) : ℕ :=
  terminalDistinctPermutationCyclePairs p.1 (terminalShortCycleLabels p.1
    (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P)

private theorem sum_ite_rootedLength_cutoff {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N)
    (P : ℕ) (w : ℝ≥0∞) :
    (∑ n ∈ Finset.range (min N P), if rootedCycleLength σ i = n + 1 then w else 0) =
      if rootedCycleLength σ i ≤ P then w else 0 := by
  let k := rootedCycleLength σ i
  have hk := rootedCycleLength_pos σ i
  have hkN := rootedCycleLength_le σ i
  change (∑ n ∈ Finset.range (min N P), if k = n + 1 then w else 0) = if k ≤ P then w else 0
  by_cases h : k ≤ P
  · rw [ite_eq_left h, Finset.sum_eq_single (k - 1)]
    · rw [ite_eq_left (by omega)]
    · intro n _ hn
      rw [ite_eq_right (by omega)]
    · intro hMiss
      exact (hMiss (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [ite_eq_right (by omega)]

private theorem ofNat_canonicalTerminalDistinctShortCyclePairs (b : Box) (A : Set (Torus b.side))
    (P : ℕ) (p : CanonicalLoopSample b) :
    (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞) =
      ∑ n ∈ Finset.range (min b.particles P), ∑ m ∈ Finset.range (min b.particles P),
        closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) p := by
  let N := b.particles
  let R := Finset.range (min N P)
  let short := terminalShortCycleLabels p.1 (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P
  let W (i : Fin N) := closedTerminalRootWeight b A i p.2
  let X (i : Fin N) (n : ℕ) := if rootedCycleLength p.1 i = n + 1 then W i else 0
  let Y (i j : Fin N) (m : ℕ) := if ¬ p.1.SameCycle i j ∧ rootedCycleLength p.1 j = m + 1 then W j else 0
  have hMem (i : Fin N) : i ∈ short ↔ canonicalPhaseZeroPosition b i p ∈ A ∧ rootedCycleLength p.1 i ≤ P := by
    simp only [short, terminalShortCycleLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      rootedCycleLength_eq_card_sameCycle]
  have hX (i : Fin N) : (∑ n ∈ R, X i n) = if i ∈ short then 1 else 0 := by
    rw [show (∑ n ∈ R, X i n) = (if rootedCycleLength p.1 i ≤ P then W i else 0) from
      sum_ite_rootedLength_cutoff p.1 i P (W i)]
    have hW : W i = if canonicalPhaseZeroPosition b i p ∈ A then 1 else 0 := by
      rfl
    rw [hW]
    by_cases hi : canonicalPhaseZeroPosition b i p ∈ A <;>
      by_cases hL : rootedCycleLength p.1 i ≤ P <;> simp [hMem, hi, hL]
  have hY (i j : Fin N) :
      (∑ m ∈ R, Y i j m) = if j ∈ short ∧ ¬ p.1.SameCycle i j then 1 else 0 := by
    by_cases h : ¬ p.1.SameCycle i j
    · simpa only [Y, X, h, not_false_eq_true, true_and, and_true] using hX j
    · simp [Y, h]
  have hWeight (n m : ℕ) :
      closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) p =
        ∑ i : Fin N, ∑ j : Fin N, X i n * Y i j m := by
    unfold closedTerminalDistinctPairLengthWeight
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    by_cases hi : rootedCycleLength p.1 i = n + 1
    · have hXi : X i n = W i := ite_eq_left hi
      rw [ite_eq_left hi, hXi]
      rfl
    · simp only [X, hi, ite_false, zero_mul]
  have hCard : (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞) =
      ∑ i ∈ short, ∑ j ∈ short, if ¬ p.1.SameCycle i j then 1 else 0 := by
    change ((terminalDistinctPermutationCyclePairs p.1 short : ℕ) : ℝ≥0∞) = _
    rw [terminalDistinctPermutationCyclePairs, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_boole (R := ℝ≥0∞) (fun j ↦ ¬ p.1.SameCycle i j) short).symm
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, (∑ n ∈ R, X i n) * (∑ m ∈ R, Y i j m) := by
      simp_rw [hX, hY]
      have hFilter : (Finset.univ.filter fun i ↦ i ∈ short) = short := by simp
      calc
        _ = ∑ i ∈ short, ∑ j ∈ short, if ¬ p.1.SameCycle i j then 1 else 0 := hCard
        _ = ∑ i : Fin N, if i ∈ short then (∑ j ∈ short, if ¬ p.1.SameCycle i j then 1 else 0) else 0 := by
          rw [← Finset.sum_filter, hFilter]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ short
          · simp only [hi, ite_true, one_mul]
            rw [show (∑ j ∈ short, if ¬ p.1.SameCycle i j then (1 : ℝ≥0∞) else 0) =
                ∑ j : Fin N, if j ∈ short then (if ¬ p.1.SameCycle i j then 1 else 0) else 0 from by
                  let f (j : Fin N) : ℝ≥0∞ := if ¬ p.1.SameCycle i j then 1 else 0
                  exact (congrArg (fun s : Finset (Fin N) ↦ ∑ j ∈ s, f j) hFilter).symm.trans
                    (Finset.sum_filter (fun j ↦ j ∈ short) f)]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ short <;> simp [hj]
          · simp [hi]
    _ = _ := by
      simp_rw [hWeight]
      simp only [Finset.sum_mul, Finset.mul_sum,
        Finset.sum_comm (s := (Finset.univ : Finset (Fin N))) (t := R)]
      exact Finset.sum_comm

/-- A common product bound for the twice-deleted partition ratios gives the
square of the one-cycle activity bound for the distinct terminal pairs. -/
theorem lintegral_canonicalTerminalDistinctShortCyclePairs_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (P : ℕ) (a : ℕ → ℝ≥0∞)
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ a n * a m) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, (canonicalTerminalDistinctShortCyclePairs b A P p : ℝ≥0∞)
        ∂canonicalLoopMeasure b v T) ≤
      (∑ n ∈ Finset.range (min b.particles P), a n * closedTerminalReturn b.side A t n) ^ 2 := by
  intro t
  let R := Finset.range (min b.particles P)
  let W (n : ℕ) := a n * closedTerminalReturn b.side A t n
  let μ := canonicalLoopMeasure b v T
  have hMeas (n m : ℕ) := measurable_closedTerminalDistinctPairLengthWeight b hA (n + 1) (m + 1)
  simp_rw [ofNat_canonicalTerminalDistinctShortCyclePairs]
  rw [lintegral_finsetSum R (fun n _ ↦ Finset.measurable_fun_sum R (fun m _ ↦ hMeas n m))]
  simp_rw [lintegral_finsetSum R (fun m _ ↦ hMeas _ m)]
  calc
    _ ≤ ∑ n ∈ R, ∑ m ∈ R, W n * W m := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      have hn' := Finset.mem_range.mp hn
      have hm' := Finset.mem_range.mp hm
      by_cases hfit : m + 1 ≤ b.particles - (n + 1)
      · have hUpper := lintegral_closedTerminalDistinctPairLengthWeight_le b v T hZ hA n m
          (lt_of_lt_of_le hn' (min_le_left _ _)) hfit
        refine hUpper.trans ?_
        calc
          _ ≤ (a n * a m) * (closedTerminalReturn b.side A t n * closedTerminalReturn b.side A t m) :=
            mul_le_mul' (hRatio n hn' m hm' hfit) le_rfl
          _ = _ := by simp only [W, mul_assoc, mul_left_comm, mul_comm]
      · have hZero (p : CanonicalLoopSample b) :=
          closedTerminalDistinctPairLengthWeight_eq_zero_of_infeasible b A n m (lt_of_not_ge hfit) p
        simp only [hZero, lintegral_zero, zero_le]
    _ = _ := by rw [pow_two, Finset.sum_mul]; simp only [Finset.mul_sum, W, R]

end
end BoseEinstein

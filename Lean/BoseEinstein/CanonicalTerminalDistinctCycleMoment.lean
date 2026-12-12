import BoseEinstein.CanonicalTerminalDistinctCycleKernels

/-! # The canonical distinct-cycle moment on a terminal region -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal
open private sum_ite_subtype closedTerminalCompanionWeight_eq_bath
  from BoseEinstein.CanonicalTerminalDistinctCycleKernels

noncomputable section

/-- The ordered terminal pairs on distinct cycles of two specified lengths. -/
def closedTerminalDistinctPairLengthWeight (b : Box) (A : Set (Torus b.side))
    (k ℓ : ℕ) (p : CanonicalLoopSample b) : ℝ≥0∞ :=
  ∑ i, if rootedCycleLength p.1 i = k then
    closedTerminalRootWeight b A i p.2 * closedTerminalCompanionWeight b p.1 A i ℓ p.2 else 0

private theorem measurable_closedTerminalCompanionWeight (b : Box) (σ : Equiv.Perm (Fin b.particles))
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (i : Fin b.particles) (k : ℕ) :
    Measurable (closedTerminalCompanionWeight b σ A i k) := by
  apply Finset.measurable_fun_sum
  intro j _
  by_cases h : ¬ σ.SameCycle i j ∧ rootedCycleLength σ j = k
  · simpa only [ite_eq_left h] using measurable_closedTerminalRootWeight b hA j
  · simpa only [ite_eq_right h] using (measurable_const : Measurable (fun _ : LoopPathSample b ↦ (0 : ℝ≥0∞)))

private theorem measurable_closedTerminalDistinctPairLengthWeight_summand
    (b : Box) {A : Set (Torus b.side)} (hA : MeasurableSet A) (k ℓ : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) :
    Measurable (fun p : LoopPathSample b ↦ if rootedCycleLength σ i = k then
      closedTerminalRootWeight b A i p * closedTerminalCompanionWeight b σ A i ℓ p else 0) := by
  by_cases h : rootedCycleLength σ i = k
  · have hF : (fun p : LoopPathSample b ↦ if rootedCycleLength σ i = k then
        closedTerminalRootWeight b A i p * closedTerminalCompanionWeight b σ A i ℓ p else 0) =
          closedTerminalRootWeight b A i * closedTerminalCompanionWeight b σ A i ℓ := by
        funext p
        exact ite_eq_left h
    rw [hF]
    exact (measurable_closedTerminalRootWeight b hA i).mul
      (measurable_closedTerminalCompanionWeight b σ hA i ℓ)
  · simpa only [ite_eq_right h] using (measurable_const : Measurable (fun _ : LoopPathSample b ↦ (0 : ℝ≥0∞)))

theorem measurable_closedTerminalDistinctPairLengthWeight (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (k ℓ : ℕ) : Measurable (closedTerminalDistinctPairLengthWeight b A k ℓ) := by
  apply measurable_from_prod_countable_right
  intro σ
  exact Finset.measurable_fun_sum Finset.univ
    (fun i _ ↦ measurable_closedTerminalDistinctPairLengthWeight_summand b hA k ℓ σ i)

private theorem sum_lintegral_closedTerminalDistinctPairLengthWeight_le
    (b : Box) (v : Interaction) (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (n m : ℕ) (hn : n + 1 ≤ b.particles) (hm : m + 1 ≤ b.particles - (n + 1)) :
    let t := T.val⁻¹ / 2
    let B := b.withParticles (b.particles - (n + 1) - (m + 1))
    (∑ σ, ∫⁻ p, closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) (σ, p)
        ∂fixedPermutationLoopMeasure b v t σ) ≤
      (b.particles.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (interactionPartitionFunction B v T) *
          (closedTerminalReturn b.side A t n * closedTerminalReturn b.side A t m)) := by
  intro t B
  let N := b.particles
  let A' := b.withParticles (N - (n + 1))
  let Z := ENNReal.ofReal (interactionPartitionFunction B v T)
  let V₁ := closedTerminalReturn b.side A t n
  let V₂ := closedTerminalReturn b.side A t m
  let F (σ : Equiv.Perm (Fin N)) (i : Fin N) :=
    ∫⁻ p, closedTerminalRootWeight b A i p * closedTerminalCompanionWeight b σ A i (m + 1) p
      ∂fixedPermutationLoopMeasure b v t σ
  have hSplit (σ : Equiv.Perm (Fin N)) :
      (∫⁻ p, closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) (σ, p)
          ∂fixedPermutationLoopMeasure b v t σ) = ∑ i, if rootedCycleLength σ i = n + 1 then F σ i else 0 := by
    unfold closedTerminalDistinctPairLengthWeight
    rw [lintegral_finsetSum _ (fun i _ ↦ measurable_closedTerminalDistinctPairLengthWeight_summand
      b hA (n + 1) (m + 1) σ i)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : rootedCycleLength σ i = n + 1 <;> simp only [h, ite_true, ite_false, lintegral_zero, F]
  have hFact : (N : ℝ≥0∞) * (((N - 1).descFactorial n : ℕ) : ℝ≥0∞) *
      (A'.particles.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    have hN : 0 < N := Nat.zero_lt_of_lt hn
    have he : N - (n + 1) = N - 1 - n := by omega
    have hp : A'.particles.factorial * (N - 1).descFactorial n = N.pred.factorial := by
      change (N - (n + 1)).factorial * (N - 1).descFactorial n = (N - 1).factorial
      rw [he]
      exact Nat.factorial_mul_descFactorial (by omega)
    have hN' : N.pred + 1 = N := Nat.succ_pred_eq_of_pos hN
    exact_mod_cast calc
      N * (N - 1).descFactorial n * A'.particles.factorial = N * N.pred.factorial := by
        rw [mul_assoc, mul_comm ((N - 1).descFactorial n), hp]
      _ = N.factorial := (show N.factorial = N * N.pred.factorial from hN' ▸ Nat.factorial_succ N.pred).symm
  have hBath := sum_closedTerminalLengthWeight_le A' v T hA m hm
  calc
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, if rootedCycleLength σ i = n + 1 then F σ i else 0 :=
      Finset.sum_congr rfl fun σ _ ↦ hSplit σ
    _ = ∑ i : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = n + 1}, F σ.val i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ sum_ite_subtype _ (fun σ ↦ F σ i)
    _ ≤ ∑ _i : Fin N, ((N - 1).descFactorial n : ℝ≥0∞) *
        ((A'.particles.factorial : ℝ≥0∞) * (Z * V₂) * V₁) := by
      apply Finset.sum_le_sum
      intro i _
      exact (sum_closedTerminalRootCompanion_le b v T hA i n (m + 1)).trans
        (mul_le_mul' le_rfl (mul_le_mul' hBath le_rfl))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ = ((N : ℝ≥0∞) * ((N - 1).descFactorial n : ℝ≥0∞) * (A'.particles.factorial : ℝ≥0∞)) *
            (Z * (V₁ * V₂)) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = _ := by rw [hFact]

/-- Two distinct cycles in the physical canonical loop law contribute the
product of their terminal returns times the twice-reduced partition ratio. -/
theorem lintegral_closedTerminalDistinctPairLengthWeight_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (n m : ℕ) (hn : n + 1 ≤ b.particles) (hm : m + 1 ≤ b.particles - (n + 1)) :
    let t := T.val⁻¹ / 2
    let B := b.withParticles (b.particles - (n + 1) - (m + 1))
    (∫⁻ p, closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) p ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (interactionPartitionFunction B v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) *
        (closedTerminalReturn b.side A t n * closedTerminalReturn b.side A t m) := by
  intro t B
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Z' := ENNReal.ofReal (interactionPartitionFunction B v T)
  let F := closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1)
  let μ := canonicalLoopMeasure b v T
  let V := closedTerminalReturn b.side A t n * closedTerminalReturn b.side A t m
  have hBound := sum_lintegral_closedTerminalDistinctPairLengthWeight_le b v T hA n m hn hm
  change (∑ σ, ∫⁻ p, F (σ, p) ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ) ≤
    (b.particles.factorial : ℝ≥0∞) * (Z' * V) at hBound
  rw [← factorial_partition_mul_lintegral_canonicalLoopMeasure b v T hZ
    (measurable_closedTerminalDistinctPairLengthWeight b hA (n + 1) (m + 1))] at hBound
  have hFac : (b.particles.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hDen : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  have h := (ENNReal.mul_le_mul_iff_right hFac (by simp)).mp hBound
  change (∫⁻ p, F p ∂μ) ≤ Z' / Z * V
  calc
    _ ≤ Z' * V / Z := (ENNReal.le_div_iff_mul_le (Or.inl hDen) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [mul_comm (∫⁻ p, F p ∂μ) Z] using h)
    _ = _ := by simp only [div_eq_mul_inv, mul_right_comm]

/-- If the second length exceeds the remaining sector size, no two distinct
cycles of those lengths can occur. -/
theorem closedTerminalDistinctPairLengthWeight_eq_zero_of_infeasible
    (b : Box) (A : Set (Torus b.side)) (n m : ℕ) (hm : b.particles - (n + 1) < m + 1)
    (p : CanonicalLoopSample b) : closedTerminalDistinctPairLengthWeight b A (n + 1) (m + 1) p = 0 := by
  unfold closedTerminalDistinctPairLengthWeight
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : rootedCycleLength p.1 i = n + 1
  · let E := rootedPermutationTailEquiv i (Nat.succ_pos n)
    let d := E ⟨p.1, hi⟩
    have hσ : rootedCycleCombine ⟨d.1.val, d.1.property.1, d.2⟩ = p.1 :=
      (rootedPermutationTailEquiv_symm_val i (Nat.succ_pos n) d.1 d.2).symm.trans
        (congrArg Subtype.val (E.symm_apply_apply ⟨p.1, hi⟩))
    have hC : closedTerminalCompanionWeight b p.1 A i (m + 1) p.2 = 0 := by
      rw [← hσ, closedTerminalCompanionWeight_eq_bath b A d.1 d.2 (m + 1) p.2]
      unfold closedTerminalLengthWeight
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro hj
      have hle := rootedCycleLength_le ((rootedTailBathIndexEquiv d.1).symm.permCongr d.2) j
      omega
    rw [ite_eq_left hi, hC, mul_zero]
  · exact ite_eq_right hi

end
end BoseEinstein

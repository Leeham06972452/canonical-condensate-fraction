import BoseEinstein.CuttingOutcomeDiscardedCount
import BoseEinstein.CuttingCollarEntropy

/-!
# Entropy cost of recording the discarded labels
-/

namespace BoseEinstein

noncomputable section

/-- A probability weight on assignments with a penalty per discarded label. -/
def cuttingAssignmentReferenceWeight {N : ℕ} (penalty : ℝ) (s : Fin N → Bool) : ℝ :=
  Real.exp (-penalty * (cuttingDiscardedCount s : ℝ)) / (1 + Real.exp (-penalty)) ^ N

theorem cuttingAssignmentReferenceWeight_pos {N : ℕ} (penalty : ℝ) (s : Fin N → Bool) :
    0 < cuttingAssignmentReferenceWeight penalty s := by
  unfold cuttingAssignmentReferenceWeight
  positivity

private theorem sum_cuttingAssignmentReferenceNumerator (N : ℕ) (penalty : ℝ) :
    (∑ s : Fin N → Bool, Real.exp (-penalty * (cuttingDiscardedCount s : ℝ))) =
      (1 + Real.exp (-penalty)) ^ N := by
  let f (_ : Fin N) (b : Bool) := if b then (1 : ℝ) else Real.exp (-penalty)
  have h (s : Fin N → Bool) :
      Real.exp (-penalty * (cuttingDiscardedCount s : ℝ)) = ∏ i, f i (s i) := by
    rw [cuttingDiscardedCount_eq_sum, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> simp [f]
  calc
    _ = ∑ s : Fin N → Bool, ∏ i, f i (s i) := Finset.sum_congr rfl (fun s _ ↦ h s)
    _ = ∏ i, ∑ c, f i c := (Fintype.prod_sum f).symm
    _ = _ := by simp only [Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem hasSum_cuttingAssignmentReferenceWeight (N : ℕ) (penalty : ℝ) :
    HasSum (cuttingAssignmentReferenceWeight (N := N) penalty) 1 := by
  have h := hasSum_fintype (cuttingAssignmentReferenceWeight (N := N) penalty)
  convert h using 1
  unfold cuttingAssignmentReferenceWeight
  rw [← Finset.sum_div, sum_cuttingAssignmentReferenceNumerator]
  exact (div_self (by positivity : (1 + Real.exp (-penalty)) ^ N ≠ 0)).symm

theorem neg_log_cuttingAssignmentReferenceWeight {N : ℕ} (penalty : ℝ) (s : Fin N → Bool) :
    -Real.log (cuttingAssignmentReferenceWeight penalty s) =
      penalty * (cuttingDiscardedCount s : ℝ) + N * Real.log (1 + Real.exp (-penalty)) := by
  unfold cuttingAssignmentReferenceWeight
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow]
  ring

/-- The entropy of the assignment is controlled by its mean discarded number. -/
theorem cuttingAssignmentEntropy_le {N : ℕ} (penalty : ℝ) (p : (Fin N → Bool) → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hP : ∑ s, p s = 1) :
    (∑ s, Real.negMulLog (p s)) ≤
      penalty * (∑ s, p s * (cuttingDiscardedCount s : ℝ)) +
        N * Real.log (1 + Real.exp (-penalty)) := by
  let q := cuttingAssignmentReferenceWeight (N := N) penalty
  have hQ : ∑ s, q s = 1 := by
    simpa only [tsum_fintype] using (hasSum_cuttingAssignmentReferenceWeight N penalty).tsum_eq
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦
    negMulLog_le_reference (hp s) (cuttingAssignmentReferenceWeight_pos penalty s))
  simp_rw [neg_log_cuttingAssignmentReferenceWeight] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP, hQ, add_sub_cancel_right] at h
  refine h.trans_eq ?_
  simp_rw [mul_add, mul_left_comm (p _) penalty]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP, one_mul]

end
end BoseEinstein

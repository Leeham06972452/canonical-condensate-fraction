import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Binomial weights for changing isolated singleton sites

For a fixed remainder of the paths, the singleton classifications give
binomial weights. The log ratio is linear in the number of changes up to
a quadratic error controlled by the smaller of the two site counts.
-/

namespace BoseEinstein

noncomputable section

private theorem log_one_sub_ge_neg_two {x : ℝ} (hx : 0 ≤ x) (hx₂ : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hinv : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
  rw [hinv] at hlog
  have hbound : x / (1 - x) ≤ 2 * x := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  linarith

private theorem log_choose_step {U J i : ℕ} (hi : i < U) :
    Real.log ↑((U + J).choose (J + i + 1)) - Real.log ↑((U + J).choose (J + i)) =
      Real.log (((U : ℝ) - i) / ((J : ℝ) + i + 1)) := by
  have hlt : J + i + 1 ≤ U + J := by omega
  have hC₁ : 0 < ((U + J).choose (J + i + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hlt)
  have hC₀ : 0 < ((U + J).choose (J + i) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hU : (0 : ℝ) < U - i := sub_pos.mpr (Nat.cast_lt.mpr hi)
  have hJ : (0 : ℝ) < (J : ℝ) + i + 1 := by positivity
  have hNat := Nat.choose_succ_right_eq (U + J) (J + i)
  rw [show U + J - (J + i) = U - i by omega] at hNat
  have h := congrArg (fun n : ℕ ↦ (n : ℝ)) hNat
  push_cast [Nat.cast_sub hi.le] at h
  have hlog := congrArg Real.log h
  rw [Real.log_mul hC₁.ne' hJ.ne', Real.log_mul hC₀.ne' hU.ne'] at hlog
  rw [Real.log_div hU.ne' hJ.ne']
  linarith

private theorem log_choose_add_ge {U J k : ℕ} {a : ℝ} (ha : 0 < a)
    (hU : a ≤ U) (hJ : a ≤ J) (hk : 2 * k ≤ U) :
    (k : ℝ) * Real.log ((U : ℝ) / J) - (3 / a) * ((k : ℝ) ^ 2 + k) ≤
      Real.log (((U + J).choose (J + k) : ℝ) / ((U + J).choose J : ℝ)) := by
  have hUi : (0 : ℝ) < U := ha.trans_le hU
  have hJi : (0 : ℝ) < J := ha.trans_le hJ
  have hC : 0 < ((U + J).choose J : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hCk : 0 < ((U + J).choose (J + k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Real.log_div hCk.ne' hC.ne']
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < U := by omega
    have hOld := ih (by omega) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hK₂ : (k : ℝ) / U ≤ 1 / 2 := by
      apply (div_le_iff₀ hUi).mpr
      have hNat : (↑(2 * (k + 1)) : ℝ) ≤ U := Nat.cast_le.mpr hk
      push_cast at hNat
      linarith
    have hK₀ : 0 ≤ (k : ℝ) / U := by positivity
    have hA : 0 < 1 - (k : ℝ) / U := by linarith
    have hB : 0 < 1 + ((k : ℝ) + 1) / J := by positivity
    have hDiv : (((U : ℝ) - k) / ((J : ℝ) + k + 1)) =
        ((U : ℝ) / J) * ((1 - (k : ℝ) / U) / (1 + ((k : ℝ) + 1) / J)) := by
      field_simp [hUi.ne', hJi.ne', hB.ne']; ring
    have hStep := log_choose_step (J := J) hkn
    rw [hDiv, Real.log_mul (div_pos hUi hJi).ne' (div_pos hA hB).ne', Real.log_div hA.ne' hB.ne'] at hStep
    have hL := log_one_sub_ge_neg_two hK₀ hK₂
    have hR := Real.log_le_sub_one_of_pos hB
    have hKu : (k : ℝ) / U ≤ (k : ℝ) / a := div_le_div_of_nonneg_left (by positivity) ha hU
    have hKj : ((k : ℝ) + 1) / J ≤ ((k : ℝ) + 1) / a := div_le_div_of_nonneg_left (by positivity) ha hJ
    have hLoss : 2 * ((k : ℝ) / a) + ((k : ℝ) + 1) / a ≤
        (3 / a) * (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) - (3 / a) * ((k : ℝ) ^ 2 + k) := by
      have hm : 0 ≤ (3 / a) * ((k : ℝ) + 1) := by positivity
      have he : (3 / a) * (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) - (3 / a) * ((k : ℝ) ^ 2 + k) -
          (2 * ((k : ℝ) / a) + ((k : ℝ) + 1) / a) = (3 / a) * ((k : ℝ) + 1) + 2 / a := by
        ring
      linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha.le]
    push_cast
    rw [show J + k + 1 = J + (k + 1) by omega] at hStep
    linarith

/-- The weight of the configurations that have `J` occupied singleton
sites among `U + J` available sites and weight `w` per singleton. -/
def singletonClassWeight (U J : ℕ) (w : ℝ) : ℝ :=
  ((U + J).choose J : ℝ) * w ^ J

private theorem singletonClassWeight_pos (U J : ℕ) {w : ℝ} (hw : 0 < w) :
    0 < singletonClassWeight U J w :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hw J)

/-- Inserting `k` singletons among the available sites gives the positive
tilt of the class weight. -/
theorem singletonClassWeight_insert_ge {U J k : ℕ} {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hU : a ≤ U) (hJ : a ≤ J) (hk : 2 * k ≤ U) :
    Real.exp ((k : ℝ) * Real.log (w * (U : ℝ) / J) - (3 / a) * ((k : ℝ) ^ 2 + k)) ≤
      singletonClassWeight (U - k) (J + k) w / singletonClassWeight U J w := by
  have hpos := div_pos (singletonClassWeight_pos (U - k) (J + k) hw) (singletonClassWeight_pos U J hw)
  rw [← Real.exp_log hpos, Real.exp_le_exp]
  have hN : U - k + (J + k) = U + J := by omega
  have hC₀ : 0 < ((U + J).choose J : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC₁ : 0 < ((U + J).choose (J + k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hu : (0 : ℝ) < U := ha.trans_le hU
  have hj : (0 : ℝ) < J := ha.trans_le hJ
  rw [singletonClassWeight, singletonClassWeight, hN,
    Real.log_div (mul_pos hC₁ (pow_pos hw _)).ne' (mul_pos hC₀ (pow_pos hw _)).ne',
    Real.log_mul hC₁.ne' (pow_pos hw _).ne', Real.log_mul hC₀.ne' (pow_pos hw _).ne',
    Real.log_pow, Real.log_pow, mul_div_assoc, Real.log_mul hw.ne' (div_pos hu hj).ne']
  have h := log_choose_add_ge ha hU hJ hk
  rw [Real.log_div hC₁.ne' hC₀.ne'] at h
  push_cast
  linarith

/-- Deleting `k` isolated singletons gives the negative tilt of the class
weight. -/
theorem singletonClassWeight_delete_ge {U J k : ℕ} {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hU : a ≤ U) (hJ : a ≤ J) (hk : 2 * k ≤ J) :
    Real.exp (-(k : ℝ) * Real.log (w * (U : ℝ) / J) - (3 / a) * ((k : ℝ) ^ 2 + k)) ≤
      singletonClassWeight (U + k) (J - k) w / singletonClassWeight U J w := by
  have hpos := div_pos (singletonClassWeight_pos (U + k) (J - k) hw) (singletonClassWeight_pos U J hw)
  rw [← Real.exp_log hpos, Real.exp_le_exp]
  have hN : U + k + (J - k) = U + J := by omega
  have hC₀ : 0 < ((U + J).choose J : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC₁ : 0 < ((U + J).choose (J - k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hu : (0 : ℝ) < U := ha.trans_le hU
  have hj : (0 : ℝ) < J := ha.trans_le hJ
  rw [singletonClassWeight, singletonClassWeight, hN,
    Real.log_div (mul_pos hC₁ (pow_pos hw _)).ne' (mul_pos hC₀ (pow_pos hw _)).ne',
    Real.log_mul hC₁.ne' (pow_pos hw _).ne', Real.log_mul hC₀.ne' (pow_pos hw _).ne',
    Real.log_pow, Real.log_pow, mul_div_assoc, Real.log_mul hw.ne' (div_pos hu hj).ne']
  have h := log_choose_add_ge ha hJ hU hk
  rw [show (J + U).choose (U + k) = (U + J).choose (J - k) by
        rw [Nat.add_comm J U, ← Nat.choose_symm (by omega : U + k ≤ U + J),
          show U + J - (U + k) = J - k by omega],
    (show (J + U).choose U = (U + J).choose J by
      rw [Nat.add_comm J U]
      exact Nat.choose_symm_add),
    show (J : ℝ) / U = ((U : ℝ) / J)⁻¹ by rw [inv_div], Real.log_inv,
    Real.log_div hC₁.ne' hC₀.ne'] at h
  push_cast [Nat.cast_sub (by omega : k ≤ J)]
  linarith

end
end BoseEinstein

import Mathlib

/-!
# Cycle renewal bound

Section 2 uses a finite-order renewal inequality for the tilted partition
functions. This file proves the induction and the resulting partition
function ratio bound.
-/

namespace BoseEinstein

open scoped BigOperators

/-- A nonnegative sequence satisfying the truncated renewal inequality
cannot drop below the starting value times the singleton weight to the
power of the renewal length. The weights are indexed starting at zero, so
the singleton weight is \(p(0)\). -/
theorem le_of_cycle_renewal {J M : ℕ} (hM : 0 < M) {p Y : ℕ → ℝ}
    (hp : ∀ k ∈ Finset.range M, 0 ≤ p k) (hsum : ∑ k ∈ Finset.range M, p k = 1)
    (hY : ∀ j ≤ J, 0 ≤ Y j)
    (hrenew : ∀ j ≤ J,
      (∑ k ∈ Finset.range (min j M), p k * Y (j - (k + 1))) ≤ Y j)
    (j₀ d : ℕ) (hd : j₀ + d ≤ J) :
    p 0 ^ M * Y j₀ ≤ Y (j₀ + d) := by
  have hzero : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
  have hp₀ : 0 ≤ p 0 := hp 0 hzero
  have hp₀₁ : p 0 ≤ 1 := hsum ▸ Finset.single_le_sum hp hzero
  have hsingle (j : ℕ) (hj : j + 1 ≤ J) : p 0 * Y j ≤ Y (j + 1) := by
    have hterm : p 0 * Y ((j + 1) - (0 + 1)) ≤
        ∑ k ∈ Finset.range (min (j + 1) M), p k * Y ((j + 1) - (k + 1)) := by
      apply Finset.single_le_sum (f := fun k ↦ p k * Y (j + 1 - (k + 1)))
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact mul_nonneg (hp k (Finset.mem_range.mpr (hk'.trans_le (min_le_right _ _))))
          (hY _ (le_trans (Nat.sub_le _ _) hj))
      · exact Finset.mem_range.mpr (lt_min (Nat.zero_lt_succ _) hM)
    simpa using hterm.trans (hrenew (j + 1) hj)
  have hfirst (e : ℕ) : j₀ + e ≤ J → p 0 ^ e * Y j₀ ≤ Y (j₀ + e) := by
    induction e with
    | zero => simp
    | succ e ih =>
      intro he
      calc
        p 0 ^ (e + 1) * Y j₀ = p 0 * (p 0 ^ e * Y j₀) := by rw [pow_succ]; ring
        _ ≤ p 0 * Y (j₀ + e) := mul_le_mul_of_nonneg_left (ih (by omega)) hp₀
        _ ≤ Y (j₀ + (e + 1)) := hsingle (j₀ + e) (by omega)
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hshort : d ≤ M
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp₀ hp₀₁ hshort)
        (hY j₀ (by omega))).trans (hfirst d hd)
    · calc
        p 0 ^ M * Y j₀ = ∑ k ∈ Finset.range M, p k * (p 0 ^ M * Y j₀) := by
          rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ ∑ k ∈ Finset.range M, p k * Y (j₀ + d - (k + 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hindex : j₀ + d - (k + 1) = j₀ + (d - (k + 1)) := by omega
          rw [hindex]
          exact mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega)) (hp k hk)
        _ ≤ Y (j₀ + d) := by
          rw [← min_eq_right (show M ≤ j₀ + d by omega)]
          exact hrenew (j₀ + d) hd

/-- The partition-function ratio obtained by applying the renewal inequality
to \(Y_j=z^jZ_j\). In the normal regime the inserted-cycle coefficients
give \(0<z<1\). -/
theorem partition_ratio_le_of_cycle_renewal {N M : ℕ} (hM : 0 < M)
    {z : ℝ} (hz : 0 < z) {p Z : ℕ → ℝ}
    (hp : ∀ k ∈ Finset.range M, 0 ≤ p k) (hp₀ : 0 < p 0)
    (hsum : ∑ k ∈ Finset.range M, p k = 1)
    (hZ : ∀ j ≤ N, 0 < Z j)
    (hrenew : ∀ j ≤ N, (∑ k ∈ Finset.range (min j M),
      p k * (z ^ (j - (k + 1)) * Z (j - (k + 1)))) ≤ z ^ j * Z j)
    {k : ℕ} (hk : k ≤ N) :
    Z (N - k) / Z N ≤ (p 0 ^ M)⁻¹ * z ^ k := by
  have hindex : N - k + k = N := Nat.sub_add_cancel hk
  have h := le_of_cycle_renewal hM hp hsum
    (fun j hj ↦ mul_nonneg (pow_nonneg hz.le j) (hZ j hj).le)
    hrenew (N - k) k hindex.le
  change p 0 ^ M * (z ^ (N - k) * Z (N - k)) ≤ z ^ (N - k + k) * Z (N - k + k) at h
  have hpow : z ^ (N - k + k) = z ^ (N - k) * z ^ k := pow_add z _ _
  rw [hpow, hindex] at h
  have hcancel : p 0 ^ M * Z (N - k) ≤ z ^ k * Z N := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos hz (N - k))).mp
    calc
      z ^ (N - k) * (p 0 ^ M * Z (N - k)) =
          p 0 ^ M * (z ^ (N - k) * Z (N - k)) := by ring
      _ ≤ z ^ (N - k) * z ^ k * Z N := h
      _ = z ^ (N - k) * (z ^ k * Z N) := by ring
  apply (div_le_iff₀ (hZ N le_rfl)).2
  simpa only [div_eq_inv_mul, mul_assoc] using
    (le_div_iff₀' (pow_pos hp₀ M)).2 hcancel


/-- The renewal majorant from the inserted-cycle inequality in equation
eq:renew. The coefficient indexed by zero corresponds to a cycle of
length one, and the normalization uses the full truncated sum. -/
theorem partition_ratio_le_of_cycle_insertion {N M : ℕ} (hM : 0 < M)
    {V z : ℝ} (hV : 0 < V) (hz : 0 < z) {a Z : ℕ → ℝ}
    (ha : ∀ k ∈ Finset.range M, 0 ≤ a k) (ha₀ : 0 < a 0)
    (hZ : ∀ j ≤ N, 0 < Z j)
    (hinsert : ∀ j ≤ N,
      (∑ k ∈ Finset.range (min j M), a k * Z (j - (k + 1))) ≤ (j : ℝ) / V * Z j)
    (hdom : (N : ℝ) / V ≤ ∑ k ∈ Finset.range M, z ^ (k + 1) * a k)
    {k : ℕ} (hk : k ≤ N) :
    Z (N - k) / Z N ≤
      ((z * a 0 / (∑ i ∈ Finset.range M, z ^ (i + 1) * a i)) ^ M)⁻¹ * z ^ k := by
  let S := ∑ i ∈ Finset.range M, z ^ (i + 1) * a i
  have hS : 0 < S :=
    (mul_pos (pow_pos hz (0 + 1)) ha₀).trans_le
      (Finset.single_le_sum (f := fun i ↦ z ^ (i + 1) * a i)
        (fun i hi ↦ mul_nonneg (pow_nonneg hz.le _) (ha i hi)) (Finset.mem_range.mpr hM))
  let p (i : ℕ) := z ^ (i + 1) * a i / S
  have hp (i : ℕ) (hi : i ∈ Finset.range M) : 0 ≤ p i :=
    div_nonneg (mul_nonneg (pow_nonneg hz.le _) (ha i hi)) hS.le
  have hp₀ : 0 < p 0 := div_pos (mul_pos (pow_pos hz _) ha₀) hS
  have hpsum : ∑ i ∈ Finset.range M, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hS.ne'
  have hrenew (j : ℕ) (hj : j ≤ N) :
      (∑ i ∈ Finset.range (min j M), p i * (z ^ (j - (i + 1)) * Z (j - (i + 1)))) ≤
        z ^ j * Z j := by
    have hcap : (j : ℝ) / V ≤ S :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hV.le).trans hdom
    calc
      (∑ i ∈ Finset.range (min j M), p i * (z ^ (j - (i + 1)) * Z (j - (i + 1)))) =
          (z ^ j / S) * ∑ i ∈ Finset.range (min j M), a i * Z (j - (i + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i + 1 ≤ j := Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans_le (min_le_left _ _))
        have hpow : z ^ (i + 1) * z ^ (j - (i + 1)) = z ^ j := by
          rw [← pow_add, Nat.add_sub_of_le hij]
        calc
          p i * (z ^ (j - (i + 1)) * Z (j - (i + 1))) =
              (z ^ (i + 1) * z ^ (j - (i + 1)) / S) * (a i * Z (j - (i + 1))) := by
            unfold p
            ring
          _ = _ := by rw [hpow]
      _ ≤ (z ^ j / S) * (S * Z j) :=
        mul_le_mul_of_nonneg_left
          ((hinsert j hj).trans (mul_le_mul_of_nonneg_right hcap (hZ j hj).le))
          (div_nonneg (pow_nonneg hz.le _) hS.le)
      _ = z ^ j * Z j := by field_simp
  simpa only [p, zero_add, pow_one] using
    partition_ratio_le_of_cycle_renewal hM hz hp hp₀ hpsum hZ hrenew hk

/-- The exponential domination used for each image of a cycle heat kernel. -/
theorem cycle_gaussian_le_exp {t a b c r : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hc : c ^ 2 ≤ 2 * a * b) :
    Real.exp (-(t * a + b * r ^ 2 / t)) ≤ Real.exp (-(t * a / 2)) * Real.exp (-(c * r)) := by
  have hnonneg : 0 ≤ (a * t - c * r) ^ 2 + (2 * a * b - c ^ 2) * r ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
  have hscale : 0 < 2 * a * t := by positivity
  have hquad : 0 ≤ (2 * a * t) * (t * a / 2 + b * r ^ 2 / t - c * r) := by
    have hid : (2 * a * t) * (t * a / 2 + b * r ^ 2 / t - c * r) =
        (a * t - c * r) ^ 2 + (2 * a * b - c ^ 2) * r ^ 2 := by
      field_simp
      ring
    rwa [hid]
  have hbound := nonneg_of_mul_nonneg_right hquad hscale
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end BoseEinstein

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Summing a canonical renewal recurrence to obtain the grand pressure. -/

namespace BoseEinstein

open Filter Set
open scoped Topology

private theorem cycleGenerating_hasDerivAt {A : ℕ → ℝ} {R z : ℝ} (hR : 0 < R)
    (hz : z ∈ Ioo (-R) R) (hA : Summable (fun n : ℕ ↦ (n : ℝ) * |A n| * R ^ (n - 1))) :
    HasDerivAt (fun x ↦ ∑' n : ℕ, A n * x ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * A (n + 1) * z ^ n) z := by
  let G (n : ℕ) (x : ℝ) := A n * x ^ n
  let D (n : ℕ) (x : ℝ) := (n : ℝ) * A n * x ^ (n - 1)
  have hDer (n : ℕ) (x : ℝ) (_hx : x ∈ Ioo (-R) R) : HasDerivAt (G n) (D n x) x := by
    simpa only [G, D, mul_assoc, mul_left_comm] using (hasDerivAt_pow n x).const_mul (A n)
  have hDom (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      ‖D n x‖ ≤ (n : ℝ) * |A n| * R ^ (n - 1) := by
    dsimp only [D]
    rw [norm_mul, norm_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.2 hx).le) _)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hZero : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hSumZero : Summable (fun n ↦ G n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have h : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    simp only [G, zero_pow h, mul_zero]
  have hSumD : Summable (fun n ↦ D n z) := hA.of_norm_bounded (fun n ↦ hDom n z hz)
  have hShift : (∑' n : ℕ, D n z) = ∑' n : ℕ, ((n : ℝ) + 1) * A (n + 1) * z ^ n := by
    have h := hSumD.tsum_eq_zero_add
    simpa only [D, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel] using h
  rw [← hShift]
  exact hasDerivAt_tsum_of_isPreconnected hA isOpen_Ioo (convex_Ioo ..).isPreconnected
    hDer hDom hZero hSumZero hz

private theorem cycleGeneratingPressure_hasDerivAt {C : ℕ → ℝ} {R z : ℝ} (hR : 0 < R)
    (hz : z ∈ Ioo (-R) R) (hC : Summable (fun n : ℕ ↦ |C n| * R ^ n)) :
    HasDerivAt (fun x ↦ ∑' n : ℕ, C n / ((n : ℝ) + 1) * x ^ (n + 1))
      (∑' n : ℕ, C n * z ^ n) z := by
  let G (n : ℕ) (x : ℝ) := C n / ((n : ℝ) + 1) * x ^ (n + 1)
  let D (n : ℕ) (x : ℝ) := C n * x ^ n
  have hDer (n : ℕ) (x : ℝ) (_hx : x ∈ Ioo (-R) R) : HasDerivAt (G n) (D n x) x := by
    have h := (hasDerivAt_pow (n + 1) x).const_mul (C n / ((n : ℝ) + 1))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
    convert h using 1
    dsimp only [D]
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hDom (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) : ‖D n x‖ ≤ |C n| * R ^ n := by
    dsimp only [D]
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.2 hx).le) _) (abs_nonneg _)
  have hZero : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hSumZero : Summable (fun n ↦ G n 0) := by
    simp only [G, zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]
  exact hasDerivAt_tsum_of_isPreconnected hC isOpen_Ioo (convex_Ioo ..).isPreconnected
    hDer hDom hZero hSumZero hz

/-- An exact canonical sector renewal gives the exponential cycle series
for the grand partition where the coefficient and first-moment series
are summable. -/
theorem grandCycleGenerating_eq_exp_of_renewal (A C : ℕ → ℝ) {R z : ℝ}
    (hR : 0 < R) (hz : z ∈ Ioo (-R) R) (hA0 : A 0 = 1)
    (hA : Summable (fun n : ℕ ↦ |A n| * R ^ n))
    (hAD : Summable (fun n : ℕ ↦ (n : ℝ) * |A n| * R ^ (n - 1)))
    (hC : Summable (fun n : ℕ ↦ |C n| * R ^ n))
    (hRec : ∀ n : ℕ, ((n : ℝ) + 1) * A (n + 1) =
      ∑ p ∈ Finset.antidiagonal n, C p.1 * A p.2) :
    (∑' n : ℕ, A n * z ^ n) =
      Real.exp (∑' n : ℕ, C n / ((n : ℝ) + 1) * z ^ (n + 1)) := by
  let F (x : ℝ) := ∑' n : ℕ, A n * x ^ n
  let P (x : ℝ) := ∑' n : ℕ, C n / ((n : ℝ) + 1) * x ^ (n + 1)
  let V (x : ℝ) := ∑' n : ℕ, C n * x ^ n
  let G (x : ℝ) := F x * Real.exp (-P x)
  have hFD (x : ℝ) (hx : x ∈ Ioo (-R) R) : HasDerivAt F (V x * F x) x := by
    have h := cycleGenerating_hasDerivAt hR hx hAD
    convert h using 1
    have hS (w : ℕ → ℝ) (hw : Summable (fun n : ℕ ↦ |w n| * R ^ n)) :
        Summable (fun n : ℕ ↦ ‖w n * x ^ n‖) := by
      apply hw.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.2 hx).le) _) (abs_nonneg _)
    change (∑' n, C n * x ^ n) * (∑' n, A n * x ^ n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hS C hC) (hS A hA)]
    apply tsum_congr
    intro n
    rw [hRec n, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [show x ^ n = x ^ p.1 * x ^ p.2 by rw [← pow_add, Finset.mem_antidiagonal.mp hp]]
    ring
  have hGD (x : ℝ) (hx : x ∈ Ioo (-R) R) : HasDerivAt G 0 x := by
    have h := (hFD x hx).mul (cycleGeneratingPressure_hasDerivAt hR hx hC).neg.exp
    convert h using 1
    change 0 = V x * F x * Real.exp (-P x) + F x * (Real.exp (-P x) * (-V x))
    ring
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hG0 : G 0 = 1 := by
    have hF0 : F 0 = 1 := by
      dsimp only [F]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp only [zero_pow hn, mul_zero]), pow_zero, mul_one, hA0]
    have hP0 : P 0 = 0 := by
      simp only [P, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero]
    simp only [G, hF0, hP0, neg_zero, Real.exp_zero, mul_one]
  have hEq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo ..).isPreconnected
    (fun x hx ↦ (hGD x hx).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := (1 : ℝ)))
    (fun x hx ↦ (hGD x hx).deriv.trans (deriv_const _ _).symm) h0 hG0
  have hGz : F z * Real.exp (-P z) = 1 := hEq hz
  have h := congrArg (fun x : ℝ ↦ x * Real.exp (P z)) hGz
  change (F z * Real.exp (-P z)) * Real.exp (P z) = 1 * Real.exp (P z) at h
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h

end BoseEinstein


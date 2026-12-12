import BoseEinstein.ComplexRadialScatteringBall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The regular radial scattering solution for a bounded coefficient

Positive Volterra iterates converge uniformly on each compact radial
interval, including at the origin. The estimates apply to a bounded
measurable coefficient in the reduced radial equation.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped Topology

noncomputable section

/-- The successive terms of the double-integral solution of
`g'' = q g` with regular initial data `g(0)=0` and `g'(0)=1`. -/
def scatteringReducedTerm (q : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun r ↦ r
  | n + 1 => fun r ↦ ∫ s in 0..r, (∫ t in 0..s, q t * scatteringReducedTerm q n t)

theorem continuous_scatteringReducedTerm {q : ℝ → ℝ} {C : ℝ}
    (hq : Measurable q) (hBound : ∀ r, ‖q r‖ ≤ C) (n : ℕ) :
    Continuous (scatteringReducedTerm q n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    have hI := intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_bounded_mul (a := a) (b := b) hq hBound ih) 0
    exact intervalIntegral.continuous_primitive (fun a b ↦ hI.intervalIntegrable a b) 0

theorem integral_monomial_factorial (A r : ℝ) (n : ℕ) :
    (∫ s in 0..r, A * s ^ n / (n.factorial : ℝ)) =
      A * r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  calc
    _ = (A / (n.factorial : ℝ)) * (∫ s in 0..r, s ^ n) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := by
      rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Bounds on each positive Volterra iterate on the positive radial axis. -/
theorem scatteringReducedTerm_nonneg_le {q : ℝ → ℝ} {C : ℝ}
    (hq : Measurable q) (hB : ∀ r, q r ∈ Icc (0 : ℝ) C) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scatteringReducedTerm q n r ∧
      scatteringReducedTerm q n r ≤ C ^ n * r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  have hC : 0 ≤ C := (hB 0).1.trans (hB 0).2
  have hNorm (s : ℝ) : ‖q s‖ ≤ C := by
    rw [Real.norm_of_nonneg (hB s).1]
    exact (hB s).2
  induction n generalizing r with
  | zero => simpa [scatteringReducedTerm] using hr
  | succ n ih =>
    let k := 2 * n + 1
    let B := C ^ (n + 1)
    let I (s : ℝ) := ∫ t in 0..s, q t * scatteringReducedTerm q n t
    have hInt : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ q t * scatteringReducedTerm q n t) volume a b :=
      fun _ _ ↦ intervalIntegrable_bounded_mul hq hNorm (continuous_scatteringReducedTerm hq hNorm n)
    have hCont : Continuous I := intervalIntegral.continuous_primitive hInt 0
    have hBnd (s : ℝ) (hs : 0 ≤ s) : 0 ≤ I s ∧ I s ≤ B * s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      refine ⟨intervalIntegral.integral_nonneg hs (fun t ht ↦ mul_nonneg (hB t).1 (ih ht.1).1), ?_⟩
      rw [← integral_monomial_factorial]
      refine intervalIntegral.integral_mono_on hs (hInt 0 s)
        (((continuous_const.mul (continuous_id.pow k)).div_const _).intervalIntegrable _ _) fun t ht ↦ ?_
      have h := mul_le_mul (hB t).2 (ih ht.1).2 (ih ht.1).1 hC
      refine h.trans_eq ?_
      dsimp only [B, k]
      rw [pow_succ]
      ring
    change 0 ≤ (∫ s in 0..r, I s) ∧ (∫ s in 0..r, I s) ≤ _
    refine ⟨intervalIntegral.integral_nonneg hr (fun s hs ↦ (hBnd s hs.1).1), ?_⟩
    have hExp : k + 1 + 1 = 2 * (n + 1) + 1 := by dsimp only [k]; omega
    rw [← hExp, ← integral_monomial_factorial]
    exact intervalIntegral.integral_mono_on hr (hCont.intervalIntegrable _ _)
      (((continuous_const.mul (continuous_id.pow (k + 1))).div_const _).intervalIntegrable _ _)
      (fun s hs ↦ (hBnd s hs.1).2)

theorem norm_scatteringReducedTerm_le_uniform {q : ℝ → ℝ} {C R : ℝ}
    (hq : Measurable q) (hB : ∀ r, q r ∈ Icc (0 : ℝ) C)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    ‖scatteringReducedTerm q n r‖ ≤ R * ((C * R ^ 2) ^ n / (n.factorial : ℝ)) := by
  have hR : 0 ≤ R := hr.1.trans hr.2
  have hC : 0 ≤ C := (hB 0).1.trans (hB 0).2
  have h := scatteringReducedTerm_nonneg_le hq hB n hr.1
  rw [Real.norm_of_nonneg h.1]
  calc
    _ ≤ C ^ n * r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := h.2
    _ ≤ C ^ n * R ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _) (pow_nonneg hC _)) (by positivity)
    _ ≤ C ^ n * R ^ (2 * n + 1) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast n.factorial_pos)
        (by exact_mod_cast Nat.monotone_factorial (show n ≤ 2 * n + 1 by omega))
    _ = _ := by rw [mul_pow, pow_succ, pow_mul]; ring

/-- The regular reduced radial wave obtained by summing the iterates. -/
def scatteringReducedSolution (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, scatteringReducedTerm q n r

theorem summable_scatteringReducedTerm {q : ℝ → ℝ} {C r : ℝ} (hq : Measurable q)
    (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    Summable (fun n ↦ scatteringReducedTerm q n r) :=
  ((Real.summable_pow_div_factorial (C * r ^ 2)).mul_left r).of_norm_bounded fun n ↦
    norm_scatteringReducedTerm_le_uniform hq hB n ⟨hr, le_rfl⟩

theorem continuousOn_scatteringReducedSolution {q : ℝ → ℝ} {C : ℝ}
    (hq : Measurable q) (hB : ∀ r, q r ∈ Icc (0 : ℝ) C) (R : ℝ) :
    ContinuousOn (scatteringReducedSolution q) (Icc 0 R) := by
  have hNorm (s : ℝ) : ‖q s‖ ≤ C := by
    rw [Real.norm_of_nonneg (hB s).1]
    exact (hB s).2
  exact continuousOn_tsum (fun n ↦ (continuous_scatteringReducedTerm hq hNorm n).continuousOn)
    ((Real.summable_pow_div_factorial (C * R ^ 2)).mul_left R)
    (fun n _ hr ↦ norm_scatteringReducedTerm_le_uniform hq hB n hr)

theorem scatteringReducedSolution_bounds {q : ℝ → ℝ} {C r : ℝ}
    (hq : Measurable q) (hB : ∀ t, q t ∈ Icc (0 : ℝ) C) (hr : 0 ≤ r) :
    r ≤ scatteringReducedSolution q r ∧ scatteringReducedSolution q r ≤ r * Real.exp (C * r ^ 2) := by
  have hS := summable_scatteringReducedTerm hq hB hr
  have hExp : (∑' n : ℕ, (C * r ^ 2) ^ n / (n.factorial : ℝ)) = Real.exp (C * r ^ 2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (C * r ^ 2)).tsum_eq
  refine ⟨?_, ?_⟩
  · change scatteringReducedTerm q 0 r ≤ ∑' n, scatteringReducedTerm q n r
    exact hS.le_tsum 0 fun n _ ↦ (scatteringReducedTerm_nonneg_le hq hB n hr).1
  · rw [scatteringReducedSolution, ← hExp, ← tsum_mul_left]
    refine hS.tsum_le_tsum ?_ ((Real.summable_pow_div_factorial (C * r ^ 2)).mul_left r)
    intro n
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_scatteringReducedTerm_le_uniform hq hB n (show r ∈ Icc 0 r from ⟨hr, le_rfl⟩))

end
end BoseEinstein

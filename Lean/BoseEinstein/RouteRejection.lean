import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-!
# Rejection along endpoint ancestor chains

After the witness estimates, a union over possible failures on each
ancestor chain has a bound independent of its depth.
-/

namespace BoseEinstein

open Finset MeasureTheory
open scoped ENNReal

private theorem succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

theorem sum_doublyExponential_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) (n : ℕ) :
    (∑ j ∈ range n, p ^ (2 ^ j : ℕ)) ≤ p / (1 - p) := by
  have hDen : 0 < 1 - p := sub_pos.mpr hp₁
  have hGeom (m : ℕ) :
      (∑ j ∈ range m, p ^ (j + 1)) * (1 - p) = p - p ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ p (m + 1)]
      ring
  calc
    _ ≤ ∑ j ∈ range n, p ^ (j + 1) := by
      refine sum_le_sum fun j _ ↦ ?_
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (succ_le_two_pow j)
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hp _) (pow_le_one₀ hp hp₁.le)
    _ ≤ p / (1 - p) := (le_div_iff₀ hDen).mpr (by rw [hGeom]; exact sub_le_self _ (pow_nonneg hp _))

/-- The sum bound applies to arbitrary measurable bad-ancestor events. No
independence of the events along the chain is required. -/
theorem routeChain_rejection_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ) (bad : ℕ → Set Ω)
    {p C : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) (hC : 0 ≤ C)
    (hBad : ∀ j < n, μ.real (bad j) ≤ C * p ^ (2 ^ j : ℕ)) :
    μ.real (⋃ j : Fin n, bad (j : ℕ)) ≤ C * (p / (1 - p)) := by
  have hSum : μ (⋃ j : Fin n, bad (j : ℕ)) ≤ ∑ j : Fin n, μ (bad (j : ℕ)) := by
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) (s := fun j : Fin n ↦ bad (j : ℕ)))
  have hFinite : (∑ j : Fin n, μ (bad (j : ℕ))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun j _ ↦ measure_ne_top μ _)
  calc
    _ ≤ (∑ j : Fin n, μ (bad (j : ℕ))).toReal := ENNReal.toReal_mono hFinite hSum
    _ = ∑ j : Fin n, μ.real (bad (j : ℕ)) := ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)
    _ ≤ ∑ j : Fin n, C * p ^ (2 ^ (j : ℕ) : ℕ) :=
      sum_le_sum fun j _ ↦ hBad j j.isLt
    _ = C * ∑ j ∈ range n, p ^ (2 ^ j : ℕ) := by
      rw [← mul_sum]
      exact congrArg (C * ·) (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ p ^ (2 ^ j : ℕ)) n)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_doublyExponential_le hp hp₁ n) hC

end BoseEinstein

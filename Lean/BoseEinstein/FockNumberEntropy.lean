import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Entropy of the particle-number weights

A geometric reference controls the Shannon entropy by a logarithm of the
mean. The entropy of the joint sector spectrum then splits into the
entropy of its number weights and the weighted entropies inside sectors.
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

/-- A probability distribution of particle numbers has logarithmic
Shannon entropy under a finite first-moment bound. -/
theorem particleNumber_entropy_le_log_mean {p : ℕ → ℝ} {m : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1)
    (hMean : HasSum (fun n ↦ p n * (n : ℝ)) m) :
    Summable (fun n ↦ Real.negMulLog (p n)) ∧
      (∑' n, Real.negMulLog (p n)) ≤ Real.log (2 + m) + 1 := by
  have hm : 0 ≤ m := hMean.tsum_eq ▸ tsum_nonneg (fun n ↦ mul_nonneg (hp n) (Nat.cast_nonneg _))
  let A := 2 + m
  let r := 1 - A⁻¹
  let q (n : ℕ) := r ^ n / A
  have hA : 0 < A := by dsimp only [A]; linarith
  have hM : 0 < 1 + m := by linarith
  have hr₀ : 0 < r := by
    dsimp only [r]
    rw [sub_pos, inv_eq_one_div, div_lt_iff₀ hA]
    dsimp only [A]
    linarith
  have hr₁ : r < 1 := by dsimp only [r]; exact sub_lt_self _ (inv_pos.mpr hA)
  have hq (n : ℕ) : 0 < q n := div_pos (pow_pos hr₀ _) hA
  have hQ : HasSum q 1 := by
    have h := (hasSum_geometric_of_lt_one hr₀.le hr₁).div_const A
    change HasSum q ((1 - r)⁻¹ / A) at h
    have hrA : 1 - r = A⁻¹ := by dsimp only [r]; ring
    rwa [hrA, inv_inv, div_self hA.ne'] at h
  have hRinv : r⁻¹ - 1 = (1 + m)⁻¹ := by
    have hrA : r = (1 + m) / A := by dsimp only [r, A]; field_simp; ring
    rw [hrA, inv_div]
    dsimp only [A]
    field_simp [hM.ne']
    ring
  have hLog : - Real.log r ≤ (1 + m)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr₀)
    simpa only [Real.log_inv, hRinv] using h
  have hLogq (n : ℕ) : -Real.log (q n) ≤ Real.log A + (n : ℝ) / (1 + m) := by
    unfold q
    rw [Real.log_div (pow_pos hr₀ n).ne' hA.ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)
    rw [div_eq_mul_inv]
    linarith
  let W (n : ℕ) := Real.log A * p n + (p n * (n : ℝ)) / (1 + m) + q n - p n
  have hW : HasSum W (Real.log A + m / (1 + m)) := by
    have h := (((hP.mul_left (Real.log A)).add (hMean.div_const (1 + m))).add hQ).sub hP
    have hC : (Real.log A * 1 + m / (1 + m)) + 1 - 1 = Real.log A + m / (1 + m) := by ring
    rwa [hC] at h
  have hB (n : ℕ) : Real.negMulLog (p n) ≤ W n := by
    by_cases hp₀ : p n = 0
    · simp only [hp₀, Real.negMulLog, neg_zero, mul_zero, zero_mul, zero_div, zero_add, sub_zero, W]
      exact (hq n).le
    have hp₁ : 0 < p n := lt_of_le_of_ne (hp n) (fun heq ↦ hp₀ heq.symm)
    have hKL := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq n) hp₁)) hp₁.le
    rw [Real.log_div (hq n).ne' hp₁.ne', show p n * (q n / p n - 1) = q n - p n by
      field_simp [hp₁.ne']] at hKL
    have h := mul_le_mul_of_nonneg_left (hLogq n) hp₁.le
    dsimp only [Real.negMulLog, W]
    rw [mul_add, ← mul_div_assoc] at h
    linarith [h, hKL]
  have h₀ (n : ℕ) : 0 ≤ Real.negMulLog (p n) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp n))
      (Real.log_nonpos (hp n) (le_hasSum hP n (fun j _ ↦ hp j)))
  have hS := hW.summable.of_nonneg_of_le h₀ hB
  have hFrac : m / (1 + m) ≤ 1 := (div_le_iff₀ hM).2 (by linarith)
  exact ⟨hS, (hasSum_le hB hS.hasSum hW).trans (add_le_add le_rfl hFrac)⟩

/-- Shannon entropy of a countable list of probabilities, in the extended reals. -/
def spectralShannonEntropy {ι : Type*} (p : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (Real.negMulLog (p i))

private theorem negMulLog_mul {x y : ℝ} :
    Real.negMulLog (x * y) = y * Real.negMulLog x + x * Real.negMulLog y := by
  by_cases hx₀ : x = 0
  · simp [hx₀, Real.negMulLog]
  by_cases hy₀ : y = 0
  · simp [hy₀, Real.negMulLog]
  unfold Real.negMulLog
  rw [Real.log_mul hx₀ hy₀]
  ring

/-- Exact entropy decomposition of the spectrum after dephasing by number. -/
theorem spectralShannonEntropy_number_sectors {ι : ℕ → Type*}
    (p : ℕ → ℝ) (q : (n : ℕ) → ι n → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1)
    (hq : ∀ n i, 0 ≤ q n i) (hQ : ∀ n, HasSum (q n) 1) :
    spectralShannonEntropy (fun i : Σ n, ι n ↦ p i.1 * q i.1 i.2) =
      spectralShannonEntropy p + ∑' n, ENNReal.ofReal (p n) * spectralShannonEntropy (q n) := by
  have hn (n : ℕ) : 0 ≤ Real.negMulLog (p n) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp n))
      (Real.log_nonpos (hp n) (le_hasSum hP n (fun j _ ↦ hp j)))
  have hi (n : ℕ) (i : ι n) : 0 ≤ Real.negMulLog (q n i) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hq n i))
      (Real.log_nonpos (hq n i) (le_hasSum (hQ n) i (fun j _ ↦ hq n j)))
  have hA (n : ℕ) : (∑' i, ENNReal.ofReal (q n i)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hq n) (hQ n).summable, (hQ n).tsum_eq, ENNReal.ofReal_one]
  have hDecomp (n : ℕ) (i : ι n) :
      ENNReal.ofReal (Real.negMulLog (p n * q n i)) =
        ENNReal.ofReal (q n i) * ENNReal.ofReal (Real.negMulLog (p n)) +
          ENNReal.ofReal (p n) * ENNReal.ofReal (Real.negMulLog (q n i)) := by
    rw [negMulLog_mul,
      ENNReal.ofReal_add (mul_nonneg (hq n i) (hn n)) (mul_nonneg (hp n) (hi n i)),
      ENNReal.ofReal_mul (hq n i), ENNReal.ofReal_mul (hp n)]
  unfold spectralShannonEntropy
  rw [ENNReal.tsum_sigma']
  simp_rw [hDecomp, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hA, one_mul]

end
end BoseEinstein

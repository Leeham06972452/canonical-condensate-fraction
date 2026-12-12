import BoseEinstein.IdealAnnulusAtomicEntropy
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shannon entropy of a matrix of measurement probabilities

A stochastic matrix with column sums bounded by one cannot decrease the
entropy. The matrix of squared overlaps of an orthonormal family with a
measurement basis has exactly these properties.
-/

namespace BoseEinstein

open scoped BigOperators ENNReal

noncomputable section

private theorem negMulLog_mixture_column {ι : Type*} (p a : ι → ℝ) {m : ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (ha₀ : ∀ i, 0 ≤ a i)
    (haS : Summable a) (ha₁ : ∑' i, a i ≤ 1)
    (hm : HasSum (fun i ↦ p i * a i) m) :
    Summable (fun i ↦ a i * Real.negMulLog (p i)) ∧
      (∑' i, a i * Real.negMulLog (p i)) ≤ Real.negMulLog m := by
  have hnonneg (i : ι) : 0 ≤ p i * a i := mul_nonneg (hp₀ i) (ha₀ i)
  have hm₀ : 0 ≤ m := by rw [← hm.tsum_eq]; exact tsum_nonneg hnonneg
  by_cases hmz : m = 0
  · subst m
    have hz (i : ι) : a i * Real.negMulLog (p i) = 0 := by
      have hi : p i * a i = 0 := le_antisymm (le_hasSum hm i (fun j _ ↦ hnonneg j)) (hnonneg i)
      rcases mul_eq_zero.1 hi with hpz | haz
      · simp only [hpz, Real.negMulLog_zero, mul_zero]
      · simp only [haz, zero_mul]
    simp only [hz, summable_zero, tsum_zero, Real.negMulLog_zero, le_refl, and_self]
  have hmpos : 0 < m := lt_of_le_of_ne hm₀ (Ne.symm hmz)
  let g (i : ι) := m * a i - (1 + Real.log m) * (p i * a i)
  have hg : HasSum g (m * (∑' i, a i) - (1 + Real.log m) * m) :=
    (haS.hasSum.mul_left m).sub (hm.mul_left (1 + Real.log m))
  have hle (i : ι) : a i * Real.negMulLog (p i) ≤ g i := by
    calc
      _ ≤ a i * (m - (1 + Real.log m) * p i) :=
        mul_le_mul_of_nonneg_left (negMulLog_tangent (hp₀ i) hmpos) (ha₀ i)
      _ = _ := by dsimp only [g]; ring
  have hs := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (ha₀ i) (Real.negMulLog_nonneg (hp₀ i) (hp₁ i))) hle hg.summable
  refine ⟨hs, (hasSum_le hle hs.hasSum hg).trans ?_⟩
  have ha := mul_le_mul_of_nonneg_left ha₁ hm₀
  unfold Real.negMulLog
  linarith

/-- The Shannon entropy of the measured distribution is at least that of
the spectral weights, for a nonnegative matrix carrying unit row sums and
column sums at most one. -/
theorem shannonEntropy_le_of_measurement_matrix {ι Ω : Type*}
    (p : ι → ℝ) (q : Ω → ℝ) (A : ι → Ω → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (hq₀ : ∀ n, 0 ≤ q n) (hq₁ : ∀ n, q n ≤ 1)
    (hA₀ : ∀ i n, 0 ≤ A i n)
    (hRows : ∀ i, HasSum (A i) 1)
    (hCols : ∀ n, Summable (fun i ↦ A i n) ∧ (∑' i, A i n) ≤ 1)
    (hMix : ∀ n, HasSum (fun i ↦ p i * A i n) (q n))
    (hS₁ : Summable (fun i ↦ Real.negMulLog (p i)))
    (hS₂ : Summable (fun n ↦ Real.negMulLog (q n))) :
    (∑' i, Real.negMulLog (p i)) ≤ ∑' n, Real.negMulLog (q n) := by
  let W (i : ι) (n : Ω) := ENNReal.ofReal (A i n * Real.negMulLog (p i))
  have hpn (i : ι) := Real.negMulLog_nonneg (hp₀ i) (hp₁ i)
  have hqn (n : Ω) := Real.negMulLog_nonneg (hq₀ n) (hq₁ n)
  have hW (i : ι) (n : Ω) := mul_nonneg (hA₀ i n) (hpn i)
  have hRow (i : ι) : (∑' n, W i n) = ENNReal.ofReal (Real.negMulLog (p i)) := by
    have h := (hRows i).mul_right (Real.negMulLog (p i))
    change (∑' n, ENNReal.ofReal (A i n * Real.negMulLog (p i))) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (hW i) h.summable, h.tsum_eq, one_mul]
  have hCol (n : Ω) : (∑' i, W i n) ≤ ENNReal.ofReal (Real.negMulLog (q n)) := by
    have h := negMulLog_mixture_column p (fun i ↦ A i n) hp₀ hp₁ (fun i ↦ hA₀ i n)
      (hCols n).1 (hCols n).2 (hMix n)
    change (∑' i, ENNReal.ofReal (A i n * Real.negMulLog (p i))) ≤ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hW i n) h.1]
    exact ENNReal.ofReal_le_ofReal h.2
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hqn)]
  rw [ENNReal.ofReal_tsum_of_nonneg hpn hS₁, ENNReal.ofReal_tsum_of_nonneg hqn hS₂]
  simp_rw [← hRow]
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum hCol

/-- The mean of a nonnegative observable after a measurement is bounded by
the spectral mean of any upper bound on its conditional expectations. -/
theorem expectation_le_of_measurement_matrix {ι Ω : Type*} (p : ι → ℝ) (q : Ω → ℝ)
    (A : ι → Ω → ℝ) (K : Ω → ℝ) (E : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ n, 0 ≤ q n) (hA : ∀ i n, 0 ≤ A i n) (hK : ∀ n, 0 ≤ K n)
    (hMix : ∀ n, HasSum (fun i ↦ p i * A i n) (q n))
    (hMean : ∀ i, ∃ m, HasSum (fun n ↦ K n * A i n) m ∧ m ≤ E i)
    (hSum : Summable (fun i ↦ p i * E i)) :
    Summable (fun n ↦ q n * K n) ∧ (∑' n, q n * K n) ≤ ∑' i, p i * E i := by
  let W (i : ι) (n : Ω) := ENNReal.ofReal (p i * (K n * A i n))
  have hW (i : ι) (n : Ω) := mul_nonneg (hp i) (mul_nonneg (hK n) (hA i n))
  have hE (i : ι) : 0 ≤ E i := by
    obtain ⟨m, hm, hme⟩ := hMean i
    exact (hm.tsum_eq ▸ tsum_nonneg (fun n ↦ mul_nonneg (hK n) (hA i n))).trans hme
  have hCol (n : Ω) : (∑' i, W i n) = ENNReal.ofReal (q n * K n) := by
    have hs : HasSum (fun i ↦ p i * (K n * A i n)) (q n * K n) :=
      ((hMix n).mul_right (K n)).congr_fun (fun _ ↦ by ring)
    change (∑' i, ENNReal.ofReal (p i * (K n * A i n))) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hW i n) hs.summable, hs.tsum_eq]
  have hRow (i : ι) : (∑' n, W i n) ≤ ENNReal.ofReal (p i * E i) := by
    obtain ⟨m, hm, hme⟩ := hMean i
    have hs := hm.mul_left (p i)
    change (∑' n, ENNReal.ofReal (p i * (K n * A i n))) ≤ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (hW i) hs.summable, hs.tsum_eq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hme (hp i))
  have hle : (∑' n, ENNReal.ofReal (q n * K n)) ≤ ENNReal.ofReal (∑' i, p i * E i) := by
    simp_rw [← hCol]
    rw [ENNReal.tsum_comm, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hp i) (hE i)) hSum]
    exact ENNReal.tsum_le_tsum hRow
  have hs : Summable (fun n ↦ q n * K n) := by
    have hne := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    refine (ENNReal.summable_toReal hne).congr (fun n ↦ ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (hq n) (hK n))
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hq n) (hK n)) hs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun i ↦ mul_nonneg (hp i) (hE i)))).1 hle

end
end BoseEinstein

import BoseEinstein.LongProbePartitionRatio
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# The active-sector ratio from short-cycle concentration

The ideal grand-canonical count has the Poisson Laplace transform. Its
lower tail survives restriction to a sector and multiplication by a
nonnegative-field, repulsive Gibbs weight, provided that the resulting
normalization loses less than the exponential concentration rate.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem exp_neg_le_one_sub_add_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  rw [Real.exp_neg]
  calc
    (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ :=
      inv_anti₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp t)
    _ ≤ 1 - t + t ^ 2 := by
      rw [← one_div]
      apply (div_le_iff₀ (show 0 < 1 + t by linarith)).2
      rw [show (1 - t + t ^ 2) * (1 + t) = 1 + t ^ 3 by ring]
      exact le_add_of_nonneg_right (pow_nonneg ht _)

/-- Exponential lower tail for a count with the ideal Poisson Laplace transform. -/
theorem longProbe_idealCycleCount_lowerTail {Ω : Type*} [MeasurableSpace Ω]
    (I : Measure Ω) [IsFiniteMeasure I] (count : Ω → ℝ) {mean ε : ℝ}
    (hmean : 0 ≤ mean) (hε : 0 ≤ ε)
    (hInt : Integrable (fun x ↦ Real.exp ((-(ε / 2)) * count x)) I)
    (hPoisson : mgf count I (-(ε / 2)) = Real.exp (mean * (Real.exp (-(ε / 2)) - 1))) :
    I.real {x | count x ≤ (1 - ε) * mean} ≤ Real.exp (-(ε ^ 2 / 4) * mean) := by
  have hε' : 0 ≤ ε / 2 := by positivity
  have he := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (exp_neg_le_one_sub_add_sq hε') 1) hmean
  calc
    _ ≤ Real.exp (-(-(ε / 2)) * ((1 - ε) * mean)) * mgf count I (-(ε / 2)) :=
      measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hε') hInt
    _ ≤ _ := by
      rw [hPoisson, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [he])

private theorem measureReal_le_scaled {Ω : Type*} [MeasurableSpace Ω]
    {P I : Measure Ω} [IsFiniteMeasure I] {c : ℝ} (hc : 0 ≤ c)
    (hdom : P ≤ ENNReal.ofReal c • I) (s : Set Ω) : P.real s ≤ c * I.real s := by
  have hfinite : ENNReal.ofReal c * I s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top I s)
  have h := hdom s
  rw [Measure.smul_apply, smul_eq_mul] at h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono hfinite h

/-- The perturbed sector retains the ideal lower-tail estimate up to the
normalization cost. Removing a cycle then bounds the partition ratio
from below. The cycle coefficient is `volume * heatTraceDiagonal / k`. -/
theorem longProbe_activePartitionRatio_ge_of_cycleCount {Ω : Type*} [MeasurableSpace Ω]
    (I P : Measure Ω) [IsFiniteMeasure I] [IsProbabilityMeasure P]
    (count : Ω → ℝ) (hcount : Measurable count) (hnonneg : ∀ x, 0 ≤ count x)
    (hcountInt : Integrable count P) {coefficient mass normalization ε : ℝ}
    {Y : ℕ → ℝ} {j k : ℕ} (hcoefficient : 0 < coefficient) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hdom : P ≤ ENNReal.ofReal (Real.exp normalization) • I)
    (hInt : Integrable (fun x ↦ Real.exp ((-(ε / 2)) * count x)) I)
    (hPoisson : mgf count I (-(ε / 2)) = Real.exp
      ((coefficient * Real.exp (-mass)) * (Real.exp (-(ε / 2)) - 1)))
    (hremove : (∫ x, count x ∂P) ≤ coefficient * (Y (j - k) / Y j)) :
    (1 - ε) * Real.exp (-mass) *
      (1 - Real.exp (normalization - (ε ^ 2 / 4) * (coefficient * Real.exp (-mass)))) ≤
      Y (j - k) / Y j := by
  let mean := coefficient * Real.exp (-mass)
  let bad := {x | count x ≤ (1 - ε) * mean}
  have hmean : 0 ≤ mean := mul_nonneg hcoefficient.le (Real.exp_nonneg _)
  have hbad : MeasurableSet bad := measurableSet_le hcount measurable_const
  have hideal := longProbe_idealCycleCount_lowerTail I count hmean hε hInt hPoisson
  have hprob : P.real bad ≤ Real.exp (normalization - (ε ^ 2 / 4) * mean) := by
    calc
      _ ≤ Real.exp normalization * I.real bad :=
        measureReal_le_scaled (Real.exp_nonneg _) hdom bad
      _ ≤ Real.exp normalization * Real.exp (-(ε ^ 2 / 4) * mean) := by gcongr
      _ = _ := by rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
  have hthreshold : 0 ≤ (1 - ε) * mean := mul_nonneg (sub_nonneg.mpr hε₁) hmean
  have hcount_ge : (1 - ε) * mean * P.real badᶜ ≤ ∫ x, count x ∂P := by
    have htest : Integrable (badᶜ.indicator fun _ ↦ (1 - ε) * mean) P :=
      (integrable_const _).indicator hbad.compl
    have he := integral_mono htest hcountInt (fun x ↦ by
      by_cases hx : x ∈ bad
      · rw [indicator_of_notMem (show x ∉ badᶜ from fun h ↦ h hx)]
        exact hnonneg x
      · rw [indicator_of_mem (mem_compl hx)]
        exact le_of_lt (lt_of_not_ge hx))
    rw [integral_indicator hbad.compl, integral_const, smul_eq_mul,
      measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, mul_comm] at he
    exact he
  have hcompl : P.real badᶜ = 1 - P.real bad := by
    rw [measureReal_compl hbad, probReal_univ]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hprob 1) hthreshold
  rw [← hcompl] at h
  apply le_of_mul_le_mul_left _ hcoefficient
  calc
    _ = (1 - ε) * mean * (1 - Real.exp (normalization - (ε ^ 2 / 4) * mean)) := by
      dsimp only [mean]
      ring
    _ ≤ _ := h.trans (hcount_ge.trans hremove)

end BoseEinstein

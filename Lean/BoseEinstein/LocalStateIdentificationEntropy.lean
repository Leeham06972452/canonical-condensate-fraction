import BoseEinstein.EntropyTail
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# Entropy bounds for replacing the upper modes

The classical chain rule bounds the cost of replacing the conditional law
of the upper modes by an independent reference law. A centered Gaussian
log-moment bound on the observable can then be used with the same entropy
inequality as in the momentum-annulus argument.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ProbabilityTheory

theorem klDiv_replace_conditional_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] (q : Measure Y) [IsProbabilityMeasure q] :
    klDiv (μ ⊗ₘ κ) (μ.prod q) ≤ klDiv (μ ⊗ₘ κ) (ν.prod q) := by
  simpa only [Measure.compProd_const] using
    (calc
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const X q) ≤
          klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const X q) := le_add_of_nonneg_left bot_le
      _ = klDiv (μ ⊗ₘ κ) (ν ⊗ₘ Kernel.const X q) :=
        (klDiv_compProd_eq_add μ ν κ (Kernel.const X q)).symm)

/-- A uniform centered log-moment bound controls the discrepancy of the
two expectations by the square root of the relative entropy. -/
theorem abs_integral_sub_le_of_centered_logExp {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hfμ : Integrable f μ)
    {C : ℝ} (hC : 0 < C) (hKL : klDiv μ ν ≠ ⊤)
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂ν))) ν)
    (hLog : ∀ t : ℝ, Real.log (∫ x, Real.exp (t * (f x - ∫ y, f y ∂ν)) ∂ν) ≤ C * t ^ 2) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ 2 * Real.sqrt (C * (klDiv μ ν).toReal) := by
  let d : ℝ := (∫ x, f x ∂μ) - (∫ x, f x ∂ν)
  let t : ℝ := d / (2 * C)
  have ht : Integrable (fun x ↦ t * (f x - ∫ y, f y ∂ν)) μ :=
    (hfμ.sub (integrable_const _)).const_mul t
  have h := (integral_le_klDiv_add_logExp μ ν ht (hExp t) hKL).trans
    (add_le_add_right (hLog t) _)
  rw [integral_const_mul, integral_sub hfμ (integrable_const _), integral_const, probReal_univ,
    one_smul] at h
  change t * d ≤ (klDiv μ ν).toReal + C * t ^ 2 at h
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * C by positivity)
  have hleft : 4 * C * (t * d) = 2 * d ^ 2 := by
    dsimp [t]
    field_simp [hC.ne']
    ring
  have hright : 4 * C * ((klDiv μ ν).toReal + C * t ^ 2) =
      4 * C * (klDiv μ ν).toReal + d ^ 2 := by
    dsimp [t]
    field_simp [hC.ne']
    ring
  rw [hleft, hright] at hs
  change |d| ≤ 2 * Real.sqrt (C * (klDiv μ ν).toReal)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  linarith

end BoseEinstein

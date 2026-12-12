import BoseEinstein.Measurement
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy and rare events

Exponential tilting gives the entropy inequality used in the normal-phase
path estimate and the momentum-annulus argument. An exponentially small
reference probability stays small when the relative entropy is
subextensive.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal

noncomputable section

theorem integral_le_klDiv_add_logExp {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Integrable f μ) (hfExp : Integrable (fun x ↦ Real.exp (f x)) ν)
    (hKL : klDiv μ ν ≠ ⊤) :
    (∫ x, f x ∂μ) ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν) := by
  obtain ⟨hAc, hInt⟩ := klDiv_ne_top_iff.1 hKL
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hfExp
  have hAc' : μ ≪ ν.tilted f := hAc.trans (absolutelyContinuous_tilted hfExp)
  have hnonneg : 0 ≤ (klDiv μ (ν.tilted f)).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_of_measure_eq hAc' (by simp), integral_llr_tilted_right hAc hf hfExp hInt,
    ← toReal_klDiv_of_measure_eq hAc (by simp)] at hnonneg
  linarith

/-- Entropy control on the probability of a reference event of mass at
most \(\exp(-t)\). The factor two in the tilted partition function appears
as the additive \(\log 2\) in the bound. -/
theorem measureReal_le_of_exp_small_reference {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (hν : ν.real A ≤ Real.exp (-t)) (hKL : klDiv μ ν ≠ ⊤) :
    μ.real A ≤ ((klDiv μ ν).toReal + Real.log 2) / t := by
  let f := A.indicator (fun _ : Ω ↦ t)
  let g := A.indicator (fun _ : Ω ↦ Real.exp t - 1)
  have hf : Integrable f μ := (integrable_const t).indicator hA
  have hg : Integrable g ν := (integrable_const (Real.exp t - 1)).indicator hA
  have he : (fun x ↦ Real.exp (f x)) = fun x ↦ 1 + g x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [f, g, Set.indicator_of_mem hx]
      ring
    · simp only [f, g, Set.indicator_of_notMem hx, Real.exp_zero, add_zero]
  have hfExp : Integrable (fun x ↦ Real.exp (f x)) ν :=
    he.symm ▸ (integrable_const (1 : ℝ)).add hg
  have h := integral_le_klDiv_add_logExp μ ν hf hfExp hKL
  have hμf : ∫ x, f x ∂μ = μ.real A * t := by
    dsimp only [f]
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
  have hνf : (∫ x, Real.exp (f x) ∂ν) = 1 + ν.real A * (Real.exp t - 1) := by
    rw [he, integral_add (integrable_const 1) hg]
    dsimp only [g]
    rw [integral_indicator hA, setIntegral_const,
      integral_const, probReal_univ, one_smul, smul_eq_mul]
  have hZ : (∫ x, Real.exp (f x) ∂ν) ≤ 2 := by
    rw [hνf]
    have hprod : ν.real A * Real.exp t ≤ 1 := by
      calc
        _ ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right hν (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [measureReal_nonneg (μ := ν) (s := A)]
  have hlog := Real.log_le_log (integral_exp_pos hfExp) hZ
  rw [hμf] at h
  exact (le_div_iff₀ ht).2 (h.trans (add_le_add_right hlog _))

end
end BoseEinstein

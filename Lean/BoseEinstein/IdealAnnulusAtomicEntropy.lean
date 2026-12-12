import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Entropy of a countable measurement in a larger reference space

A measurement supported on countably many different atoms has relative
entropy equal to its expected reference energy minus the Shannon entropy
of its outcomes.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal BigOperators

noncomputable section

theorem negMulLog_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Real.negMulLog x ≤ a - (1 + Real.log a) * x := by
  by_cases h : x = 0
  · subst x
    simpa only [Real.negMulLog_zero, mul_zero, sub_zero] using ha.le
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hx')) hx
  have hdiv : x * (a / x) = a := by field_simp
  rw [Real.log_div ha.ne' hx'.ne', mul_sub, mul_sub, hdiv, mul_one] at ht
  unfold Real.negMulLog
  linarith

theorem summable_referenceAtomMass {Ω X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : Ω → X} (hinj : Function.Injective F) :
    Summable (fun n ↦ ν.real {F n}) := by
  classical
  apply summable_of_sum_le (fun _ ↦ measureReal_nonneg) (c := 1)
  intro s
  have hdisj : (↑s : Set Ω).PairwiseDisjoint (fun n ↦ ({F n} : Set X)) := by
    intro i _ j _ hij
    change Disjoint ({F i} : Set X) {F j}
    rw [Set.disjoint_singleton_left, Set.mem_singleton_iff]
    exact fun h ↦ hij (hinj h)
  rw [← measureReal_biUnion_finset hdisj (fun n _ ↦ measurableSet_singleton (F n))]
  exact measureReal_le_one

/-- A measured probability law on a countable type embedded in a reference
space has an explicit finite entropy whenever its reference energy is
integrable. -/
theorem klDiv_map_eq_crossEntropy_sub_shannon {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω → X) (hF : Measurable F) (hinj : Function.Injective F) (U : Ω → ℝ)
    (hq : ∀ n, ν.real {F n} = Real.exp (-U n))
    (hU : Summable (fun n ↦ μ.real {n} * U n)) :
    Summable (fun n ↦ Real.negMulLog (μ.real {n})) ∧
    klDiv (μ.map F) ν ≠ ⊤ ∧
    (klDiv (μ.map F) ν).toReal =
      (∑' n, μ.real {n} * U n) - ∑' n, Real.negMulLog (μ.real {n}) := by
  let p (n : Ω) := μ.real {n}
  let q (n : Ω) := ν.real {F n}
  let H (n : Ω) := Real.negMulLog (p n)
  have hp₀ (n : Ω) : 0 ≤ p n := measureReal_nonneg
  have hp₁ (n : Ω) : p n ≤ 1 := measureReal_le_one
  have hqeq (n : Ω) : q n = Real.exp (-U n) := hq n
  have hq₀ (n : Ω) : 0 < q n := (hqeq n).symm ▸ Real.exp_pos _
  have hqne (n : Ω) : ν {F n} ≠ 0 := fun h ↦ by
    have hqpos := hq₀ n
    exact (lt_irrefl (0 : ℝ)) (by simpa only [q, measureReal_def, h, ENNReal.toReal_zero] using hqpos)
  have hsH : Summable H := by
    refine Summable.of_nonneg_of_le (fun n ↦ Real.negMulLog_nonneg (hp₀ n) (hp₁ n)) ?_
      ((summable_referenceAtomMass ν hinj).add hU)
    intro n
    have h := negMulLog_tangent (hp₀ n) (hq₀ n)
    have hlog : Real.log (q n) = -U n := by rw [hqeq n, Real.log_exp]
    rw [hlog] at h
    exact h.trans (by have hp' := hp₀ n; linarith)
  have hμp (n : Ω) : μ.map F {F n} = μ {n} := by
    rw [Measure.map_apply hF (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, hinj.eq_iff]
  have h_ac : μ.map F ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ by
    rw [Measure.map_apply hF hs]
    have hempty : F ⁻¹' s = ∅ := eq_empty_iff_forall_notMem.2 (fun n hn ↦
      hqne n (measure_mono_null (singleton_subset_iff.2 hn) hzero))
    rw [hempty, measure_empty]
  have hllr (n : Ω) : p n * llr (μ.map F) ν (F n) = p n * U n - H n := by
    have hRN_mul := Measure.setLIntegral_rnDeriv' h_ac (measurableSet_singleton (F n))
    rw [lintegral_singleton, hμp n] at hRN_mul
    have hRN : (μ.map F).rnDeriv ν (F n) = μ {n} / ν {F n} := by
      rw [← hRN_mul, ENNReal.mul_div_cancel_right (hqne n) (measure_ne_top _ _)]
    change p n * Real.log ((μ.map F).rnDeriv ν (F n)).toReal = _
    rw [hRN, ENNReal.toReal_div]
    change p n * Real.log (p n / q n) = _
    by_cases hz : p n = 0
    · simp only [H, hz, zero_mul, Real.negMulLog_zero, sub_zero]
    · rw [Real.log_div hz (hq₀ n).ne', hqeq n, Real.log_exp]
      unfold H Real.negMulLog
      ring
  let φ := llr (μ.map F) ν ∘ F
  have hφ : Integrable φ μ := by
    rw [← Measure.sum_smul_dirac μ]
    refine (integrable_sum_dirac_iff (fun n ↦ measure_ne_top μ {n})).2 ?_
    refine (hU.sub hsH).norm.congr (fun n ↦ ?_)
    change ‖p n * U n - H n‖ = p n * ‖llr (μ.map F) ν (F n)‖
    rw [← hllr n, norm_mul, Real.norm_of_nonneg (hp₀ n)]
  have hmeas : Measurable (llr (μ.map F) ν) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.log
  have h_int : Integrable (llr (μ.map F) ν) (μ.map F) :=
    (integrable_map_measure hmeas.aestronglyMeasurable hF.aemeasurable).2 hφ
  refine ⟨hsH, klDiv_ne_top_iff.2 ⟨h_ac, h_int⟩, ?_⟩
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  rw [toReal_klDiv_of_measure_eq h_ac (by simp), integral_map hF.aemeasurable h_int.aestronglyMeasurable]
  change (∫ x, φ x ∂μ) = _
  rw [integral_countable hφ]
  calc
    _ = ∑' n, (p n * U n - H n) := tsum_congr hllr
    _ = _ := hU.tsum_sub hsH

end
end BoseEinstein

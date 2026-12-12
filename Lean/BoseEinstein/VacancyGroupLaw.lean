import BoseEinstein.VacancyBernoulliTail
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Vacancy outcomes under product confinement

Conditioning independent groups on a product of acceptable path events
preserves the product law of their vacancy indicators.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- Vacancy probability in a single group conditioned on its acceptable event. -/
def groupVacancyProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A U : Set Ω) : ℝ :=
  (μ (A ∩ U)).toReal / (μ A).toReal

theorem groupVacancyProbability_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A U : Set Ω) (hA : μ A ≠ 0) : groupVacancyProbability μ A U ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  apply (div_le_one (ENNReal.toReal_pos hA (measure_ne_top μ A))).mpr
  exact ENNReal.toReal_mono (measure_ne_top μ A) (measure_mono inter_subset_left)

/-- The rectangular event of an assignment of vacancies to groups. -/
def groupVacancyOutcome {I : Type*} {Ω : I → Type*} (A U : ∀ i, Set (Ω i)) (s : I → Bool) :
    Set (∀ i, Ω i) :=
  univ.pi (fun i ↦ A i ∩ if s i then U i else (U i)ᶜ)

private theorem measurableSet_groupVacancyOutcome {I : Type*} [Fintype I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (A U : ∀ i, Set (Ω i)) (hA : ∀ i, MeasurableSet (A i))
    (hU : ∀ i, MeasurableSet (U i)) (s : I → Bool) : MeasurableSet (groupVacancyOutcome A U s) := by
  apply MeasurableSet.pi countable_univ
  intro i _
  cases h : s i with
  | false => simpa only [h, Bool.false_eq_true, ite_false] using (hA i).inter (hU i).compl
  | true => simpa only [h, ite_true] using (hA i).inter (hU i)

/-- The conditional probability of an assignment is the product of
the conditional one-group probabilities. -/
theorem groupVacancyOutcome_measure_toReal_div {I : Type*} [Fintype I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (A U : ∀ i, Set (Ω i)) (hA : ∀ i, μ i (A i) ≠ 0) (hU : ∀ i, MeasurableSet (U i)) (s : I → Bool) :
    (Measure.pi μ (groupVacancyOutcome A U s)).toReal / (Measure.pi μ (univ.pi A)).toReal =
      cuttingLabelProbability (fun i ↦ groupVacancyProbability (μ i) (A i) (U i)) s := by
  unfold groupVacancyOutcome cuttingLabelProbability
  rw [Measure.pi_pi, Measure.pi_pi, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases s i
  · simp only [Bool.false_eq_true, ite_false]
    have h := measure_inter_add_sdiff (μ := μ i) (A i) (hU i)
    have hR := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
    have hp := (ENNReal.toReal_pos (hA i) (measure_ne_top _ _)).ne'
    unfold groupVacancyProbability
    rw [show A i ∩ (U i)ᶜ = A i \ U i from rfl]
    apply (div_eq_iff hp).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp]
    linarith
  · simp only [ite_true, groupVacancyProbability]

private theorem disjoint_groupVacancyOutcome {I : Type*} {Ω : I → Type*}
    (A U : ∀ i, Set (Ω i)) {s t : I → Bool} (h : s ≠ t) :
    Disjoint (groupVacancyOutcome A U s) (groupVacancyOutcome A U t) := by
  rw [Set.disjoint_left]
  intro x hs ht
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! hh
    exact h (funext hh)
  have hs' := (mem_univ_pi.mp hs i).2
  have ht' := (mem_univ_pi.mp ht i).2
  cases hs₀ : s i <;> cases ht₀ : t i
  · exact hi (hs₀.trans ht₀.symm)
  · exact (show x i ∉ U i from by simpa only [hs₀, Bool.false_eq_true, ite_false, mem_compl_iff] using hs')
      (show x i ∈ U i from by simpa only [ht₀, ite_true] using ht')
  · exact (show x i ∉ U i from by simpa only [ht₀, Bool.false_eq_true, ite_false, mem_compl_iff] using ht')
      (show x i ∈ U i from by simpa only [hs₀, ite_true] using hs')
  · exact hi (hs₀.trans ht₀.symm)

/-- The conditional probability of few vacancies in confined independent
groups has the Bernoulli lower-tail bound. -/
theorem groupVacancyOutcome_lowCount_le {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (A U : ∀ i, Set (Ω i)) (hA : ∀ i, MeasurableSet (A i)) (hA₀ : ∀ i, μ i (A i) ≠ 0)
    (hU : ∀ i, MeasurableSet (U i)) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    let S := Finset.univ.filter (fun s : I → Bool ↦ selectedSiteCount s ≤ q)
    let p (i : I) := groupVacancyProbability (μ i) (A i) (U i)
    (Measure.pi μ (⋃ s ∈ S, groupVacancyOutcome A U s)).toReal / (Measure.pi μ (univ.pi A)).toReal ≤
      Real.exp (t * q - (1 - Real.exp (-t)) * ∑ i, p i) := by
  intro S p
  have hM (s : I → Bool) := measurableSet_groupVacancyOutcome A U hA hU s
  have hdis : (↑S : Set (I → Bool)).PairwiseDisjoint (groupVacancyOutcome A U) :=
    fun _ _ _ _ h ↦ disjoint_groupVacancyOutcome A U h
  rw [measure_biUnion_finset hdis (fun s _ ↦ hM s)]
  rw [ENNReal.toReal_sum (fun s _ ↦ measure_ne_top (Measure.pi μ) (groupVacancyOutcome A U s)), Finset.sum_div]
  have hEq (s : I → Bool) :
      (Measure.pi μ (groupVacancyOutcome A U s)).toReal / (Measure.pi μ (univ.pi A)).toReal =
        cuttingLabelProbability p s := groupVacancyOutcome_measure_toReal_div μ A U hA₀ hU s
  simp_rw [hEq]
  exact independentVacancyCount_lowerTail_le p
    (fun i ↦ (groupVacancyProbability_mem_Icc (μ i) (A i) (U i) (hA₀ i)).1)
    (fun i ↦ (groupVacancyProbability_mem_Icc (μ i) (A i) (U i) (hA₀ i)).2) ht q

end
end BoseEinstein

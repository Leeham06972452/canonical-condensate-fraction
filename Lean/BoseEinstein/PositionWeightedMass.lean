import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.LocalCellSelection

/-!
# L² continuity of bounded position observables
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

/-- A bounded nonnegative weight times the density of an L² wave is integrable. -/
theorem integrable_weighted_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, f x ≤ M)
    (ψ : Lp ℂ 2 μ) : Integrable (fun x ↦ f x * ‖ψ x‖ ^ 2) μ := by
  have hψ : Integrable (fun x ↦ ‖ψ x‖ ^ 2) μ := (Lp.memLp ψ).integrable_norm_pow (by norm_num)
  refine (hψ.const_mul M).mono' (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  refine Eventually.of_forall (fun x ↦ ?_)
  change ‖f x * ‖ψ x‖ ^ 2‖ ≤ M * ‖ψ x‖ ^ 2
  rw [Real.norm_of_nonneg (mul_nonneg (h₀ x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)

/-- A bounded nonnegative position weight gives a continuous quadratic
observable on complex L². -/
theorem continuous_integral_weighted_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, f x ≤ M) :
    Continuous (fun ψ : Lp ℂ 2 μ ↦ ∫ x, f x * ‖ψ x‖ ^ 2 ∂μ) := by
  let g (x : X) := Real.sqrt (f x)
  have hg : Measurable (fun x ↦ (g x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hf)
  have hgLp : MemLp (fun x ↦ (g x : ℂ)) ∞ μ := by
    refine memLp_top_of_bound hg.aestronglyMeasurable (Real.sqrt M) (Eventually.of_forall (fun x ↦ ?_))
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM x)
  have hEq (ψ : Lp ℂ 2 μ) : (∫ x, f x * ‖ψ x‖ ^ 2 ∂μ) =
      ‖boundedRealMultiplication g hgLp ψ‖ ^ 2 := by
    rw [norm_sq_boundedRealMultiplication_eq_integral]
    exact integral_congr_ae (Eventually.of_forall (fun x ↦ by
      change f x * ‖ψ x‖ ^ 2 = g x ^ 2 * ‖ψ x‖ ^ 2
      rw [show g x ^ 2 = f x from Real.sq_sqrt (h₀ x)]))
  rw [funext hEq]
  exact (boundedRealMultiplication g hgLp).continuous.norm.pow 2

/-- The multiple-occupation count is a measurable real-valued observable. -/
theorem measurable_localMultipleCount_real {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [LinearOrder ι] {Q : Set X} (hQ : MeasurableSet Q) :
    Measurable (fun z : ι → X ↦ (localMultipleCount Q z : ℝ)) := by
  let A (i j : ι) := {z : ι → X | z i ∈ Q ∧ selectedCellPartner (localCellLabels Q z) i = some j}
  have hA (i j : ι) : MeasurableSet (A i j) := ((measurable_pi_apply i) hQ).inter
    (measurableSet_localCellPartner hQ i j)
  have hEq (z : ι → X) : (localMultipleCount Q z : ℝ) =
      ∑ i : ι, ∑ j : ι, (A i j).indicator (fun _ ↦ (1 : ℝ)) z := by
    have h := localMultipleCount_mul_eq_sum_chosen Q z 1
    simpa only [mul_one, indicator, A, mem_ofPred_eq] using h
  rw [funext hEq]
  exact Finset.measurable_fun_sum _ (fun i _ ↦
    Finset.measurable_fun_sum _ (fun j _ ↦ measurable_const.indicator (hA i j)))

theorem localMultipleCount_le_labels {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) :
    localMultipleCount Q z ≤ Fintype.card ι := by
  unfold localMultipleCount
  split
  · exact Finset.card_le_univ _
  · exact Nat.zero_le _

theorem continuous_integral_localMultipleCount {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [LinearOrder ι] {μ : Measure (ι → X)} {Q : Set X} (hQ : MeasurableSet Q) :
    Continuous (fun ψ : Lp ℂ 2 μ ↦ ∫ X, (localMultipleCount Q X : ℝ) * ‖ψ X‖ ^ 2 ∂μ) :=
  continuous_integral_weighted_norm_sq (fun X ↦ (localMultipleCount Q X : ℝ))
    (measurable_localMultipleCount_real hQ) (fun _ ↦ Nat.cast_nonneg _)
    (M := Fintype.card ι) (fun X ↦ by exact_mod_cast localMultipleCount_le_labels Q X)

end
end BoseEinstein

import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.VacancyCutoffBounds
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Total localized mass for a vacancy grid

The one-body vacancy functions yield multiplication operators on
the configuration Hilbert space. The pointwise mass bound for their
products integrates against the squared wave.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

/-- Apply a site's one-body vacancy cutoff to all particles. -/
def vacancyProductCutoff (b : Box) (c : Torus b.side → ℝ) (X : Configuration b) : ℝ :=
  ∏ i, c (X i)

private theorem vacancyProductCutoff_mem_Icc (b : Box) {c : Torus b.side → ℝ}
    (hBound : ∀ x, c x ∈ Icc (0 : ℝ) 1) (X : Configuration b) :
    vacancyProductCutoff b c X ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ ↦ (hBound (X i)).1),
    Finset.prod_le_one₀ (fun i _ ↦ (hBound (X i)).1) (fun i _ ↦ (hBound (X i)).2)⟩

private theorem measurable_vacancyProductCutoff (b : Box) {c : Torus b.side → ℝ} (hc : Measurable c) :
    Measurable (vacancyProductCutoff b c) :=
  Finset.measurable_fun_prod _ (fun i _ ↦ hc.comp (measurable_pi_apply i))

/-- The product cutoff is bounded by one on all configurations. -/
theorem vacancyProductCutoff_memLp (b : Box) {c : Torus b.side → ℝ} (hc : Measurable c)
    (hBound : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    MemLp (fun X ↦ (vacancyProductCutoff b c X : ℂ)) ∞ volume := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_vacancyProductCutoff b hc)).aestronglyMeasurable 1
  exact Eventually.of_forall fun X ↦ by
    change ‖(vacancyProductCutoff b c X : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (vacancyProductCutoff_mem_Icc b hBound X).1]
    exact (vacancyProductCutoff_mem_Icc b hBound X).2

set_option maxHeartbeats 700000 in
/-- The squared norms of all localized copies of a normalized input
sum to at least the number of sites minus the particle number. -/
theorem sum_norm_sq_vacancyProductCutoff_ge {I : Type*} [Fintype I] (b : Box)
    (c : I → Torus b.side → ℝ) (hc : ∀ i, Measurable (c i))
    (hBound : ∀ i x, c i x ∈ Icc (0 : ℝ) 1)
    (hSep : ∀ x i k, i ≠ k → c i x < 1 → c k x = 1)
    (ψ : ConfigurationL2 b) (hψ : ‖ψ‖ = 1) :
    (Fintype.card I : ℝ) - (b.particles : ℝ) ≤
      ∑ i, ‖boundedRealMultiplication (vacancyProductCutoff b (c i))
        (vacancyProductCutoff_memLp b (hc i) (hBound i)) ψ‖ ^ 2 := by
  let μ := (volume : Measure (Configuration b))
  let P (i : I) := vacancyProductCutoff b (c i)
  let D := (Fintype.card I : ℝ) - (b.particles : ℝ)
  have hψI : Integrable (fun X ↦ ‖ψ X‖ ^ 2) μ := (Lp.memLp ψ).integrable_norm_pow (by norm_num)
  have hψN : (∫ X, ‖ψ X‖ ^ 2 ∂μ) = 1 := by
    have h := norm_toLp_complex_sq (Lp.memLp ψ)
    rw [Lp.toLp_coeFn, hψ, one_pow] at h
    exact h.symm
  have hI (i : I) : Integrable (fun X ↦ P i X ^ 2 * ‖ψ X‖ ^ 2) μ := by
    apply hψI.mono' (((measurable_vacancyProductCutoff b (hc i)).pow_const 2).aestronglyMeasurable.mul
      hψI.aestronglyMeasurable)
    exact Eventually.of_forall fun X ↦ by
      change ‖P i X ^ 2 * ‖ψ X‖ ^ 2‖ ≤ ‖ψ X‖ ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hP := vacancyProductCutoff_mem_Icc b (hBound i) X
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hP.1 hP.2)
  calc
    _ = ∫ X, D * ‖ψ X‖ ^ 2 ∂μ := by rw [integral_const_mul, hψN, mul_one]
    _ ≤ ∫ X, ∑ i, P i X ^ 2 * ‖ψ X‖ ^ 2 ∂μ := by
      apply integral_mono (hψI.const_mul D) (integrable_finsetSum _ (fun i _ ↦ hI i))
      intro X
      change D * ‖ψ X‖ ^ 2 ≤ ∑ i, P i X ^ 2 * ‖ψ X‖ ^ 2
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [D, P, vacancyProductCutoff, Fintype.card_fin] using sum_vacancyCutoff_sq_ge c hBound hSep X
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hI i)]
      exact Finset.sum_congr rfl (fun i _ ↦ (norm_sq_boundedRealMultiplication_eq_integral _ _ ψ).symm)

end
end BoseEinstein

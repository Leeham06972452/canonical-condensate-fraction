import BoseEinstein.AnnulusChernoff
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.InfinitePi

/-!
# Geometric occupation measures

The ideal reference counts particles in each mode starting at zero. The
one-mode first and second moments follow from the weighted geometric
series, and the product law gives the exponential estimate for a finite
collection of modes.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

private theorem geometric_complement_norm_lt_one {p : unitInterval} (hp : p ≠ 0) :
    ‖1 - (p : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr p.property.2)]
  have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (fun h ↦ hp (Subtype.ext h.symm))
  linarith

theorem geometric_integrable_count {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff hp]
  refine ((hasSum_coe_mul_geometric_of_norm_lt_one
    (geometric_complement_norm_lt_one hp)).mul_left (p : ℝ)).summable.congr (fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  ring

theorem geometric_integrable_count_sq {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff hp]
  refine ((hasSum_sq_mul_geometric_of_norm_lt_one
    (geometric_complement_norm_lt_one hp)).mul_left (p : ℝ)).summable.congr (fun n ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  ring

theorem geometric_count_mean {p : unitInterval} (hp : p ≠ 0) :
    (∫ n : ℕ, (n : ℝ) ∂geometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) := by
  have hp' : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  rw [integral_geometricMeasure hp]
  calc
    _ = ∑' n : ℕ, (p : ℝ) * ((n : ℝ) * (1 - (p : ℝ)) ^ n) := by
      apply tsum_congr
      intro n
      rw [smul_eq_mul]
      ring
    _ = _ := by
      rw [((hasSum_coe_mul_geometric_of_norm_lt_one
        (geometric_complement_norm_lt_one hp)).mul_left (p : ℝ)).tsum_eq]
      rw [sub_sub_cancel]
      field_simp

theorem geometric_count_secondMoment {p : unitInterval} (hp : p ≠ 0) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂geometricMeasure p) =
      (1 - (p : ℝ)) * (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hp' : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  rw [integral_geometricMeasure hp]
  calc
    _ = ∑' n : ℕ, (p : ℝ) * ((n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ n) := by
      apply tsum_congr
      intro n
      rw [smul_eq_mul]
      ring
    _ = _ := by
      rw [((hasSum_sq_mul_geometric_of_norm_lt_one
        (geometric_complement_norm_lt_one hp)).mul_left (p : ℝ)).tsum_eq]
      rw [sub_sub_cancel]
      field_simp
      ring

/-- A finite product of geometric occupations has an explicit lower-tail
estimate in terms of the one-mode means and second moments. -/
theorem geometricProduct_lower_tail {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hp : ∀ i, p i ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (deficit : ℝ) :
    (Measure.pi (fun i ↦ geometricMeasure (p i))).real
        {n : ι → ℕ | (∑ i, (n i : ℝ)) ≤ (∑ i, (1 - (p i : ℝ)) / (p i : ℝ)) - deficit} ≤
      Real.exp (-t * deficit +
        (t ^ 2 / 2) * ∑ i, (1 - (p i : ℝ)) * (2 - (p i : ℝ)) / (p i : ℝ) ^ 2) := by
  let μ (i : ι) := geometricMeasure (p i)
  let X (i : ι) (n : ι → ℕ) := (n i : ℝ)
  have hInd : iIndepFun X (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ (n : ℕ) ↦ (n : ℝ))
      (fun _ ↦ (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).aemeasurable)
  have hX (i : ι) : Integrable (X i) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (geometric_integrable_count (hp i))
  have hX2 (i : ι) : Integrable (fun n ↦ X i n ^ 2) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (geometric_integrable_count_sq (hp i))
  have mean (i : ι) : (∫ n, X i n ∂Measure.pi μ) = (1 - (p i : ℝ)) / (p i : ℝ) := by
    have hpres := measurePreserving_eval μ i
    calc
      _ = ∫ n : ℕ, (n : ℝ) ∂(Measure.pi μ).map (Function.eval i) :=
        (integral_map hpres.measurable.aemeasurable
          (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable).symm
      _ = _ := by rw [hpres.map_eq]; exact geometric_count_mean (hp i)
  have secondMoment (i : ι) : (∫ n, X i n ^ 2 ∂Measure.pi μ) =
      (1 - (p i : ℝ)) * (2 - (p i : ℝ)) / (p i : ℝ) ^ 2 := by
    have hpres := measurePreserving_eval μ i
    calc
      _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(Measure.pi μ).map (Function.eval i) :=
        (integral_map hpres.measurable.aemeasurable
          (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable).symm
      _ = _ := by rw [hpres.map_eq]; exact geometric_count_secondMoment (hp i)
  simpa only [X, mean, secondMoment] using
    independent_lower_tail_of_secondMoments (Measure.pi μ) Finset.univ X
      hInd hX hX2 (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ht deficit

end
end BoseEinstein

import BoseEinstein.ScatteringTrialListDeletion
import BoseEinstein.ScatteringTrialPoissonLists

/-!
# The Poisson deletion bound for Jastrow products

The positions of individual particles are indexed separately from the
list labels. An embedding identifies the surviving particle labels with
the particles in the unselected lists.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]

/-- The marked Jastrow expectation is at most the product of the
normalization and the unweighted marked expectation. Every particle
removed by the marked term belongs to a list in the ordered selection. -/
theorem scatteringTrialPoissonMarkedExpectation_jastrow_le
    (μ : Measure A) [IsProbabilityMeasure μ] (r : ℝ≥0) (k : ℕ)
    (Label : ∀ n : ℕ, (Fin n → A) → Type*)
    [∀ n x, Fintype (Label n x)] [∀ n x, LinearOrder (Label n x)]
    (position : ∀ n x, Label n x → E) (listLabel : ∀ n x, Label n x → Fin n)
    (survive : ∀ (n : ℕ) (e : Fin k ↪ Fin (k + n)) (x : Fin (k + n) → A),
      Label n (scatteringTrialDeleteLists e x) ↪ Label (k + n) x)
    (hRange : ∀ n e x, Set.range (survive n e x) = {i | listLabel (k + n) x i ∉ Set.range e})
    (hPosition : ∀ n e x, position n (scatteringTrialDeleteLists e x) = position (k + n) x ∘ survive n e x)
    (marked : ∀ (n : ℕ) (_ : Fin k ↪ Fin (k + n)) (x : Fin (k + n) → A), Finset (Label (k + n) x))
    (hMarked : ∀ n e x, ∀ i ∈ marked n e x, listLabel (k + n) x i ∈ Set.range e)
    {f : E → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (hMeas : ∀ n, Measurable (fun x ↦ ENNReal.ofReal (scatteringTrialFactor f (position n x) ^ 2)))
    {cost : (Fin k → A) → ℝ≥0∞} (hCost : Measurable cost) :
    scatteringTrialPoissonMarkedExpectation μ r k (fun n e x ↦ cost (x ∘ e) *
      ENNReal.ofReal (scatteringTrialDeletedFactor f (position (k + n) x) (marked n e x) ^ 2)) ≤
      scatteringTrialPoissonListExpectation μ r (fun n x ↦
        ENNReal.ofReal (scatteringTrialFactor f (position n x) ^ 2)) *
      scatteringTrialPoissonMarkedExpectation μ r k (fun _ e x ↦ cost (x ∘ e)) := by
  apply scatteringTrialPoissonMarkedExpectation_le μ r k hCost hMeas
  intro n e x
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (scatteringTrialDeletedFactor_mem_Icc hf _ _).1 _ 2
  rw [hPosition]
  exact scatteringTrialDeletedFactor_le_of_drop_markedLists hf heven (position (k + n) x)
    (listLabel (k + n) x) (Set.range e) (marked n e x) (survive n e x) (hRange n e x) (hMarked n e x)

end
end BoseEinstein

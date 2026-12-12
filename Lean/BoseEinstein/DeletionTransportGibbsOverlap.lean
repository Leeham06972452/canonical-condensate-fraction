import BoseEinstein.DeletionTransportOverlapBound
import BoseEinstein.DeletionTransportSectionProducts

/-!
# Comparing the conditional likelihoods before and after deleting edges

The exterior configuration is fixed in this argument. Individual weights
include its exclusions. The two resamplings each select a union of blocks
from the partition into exclusive sets and common singletons.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

variable {J X : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)]

/-- The weight with all original exclusion edges retained in block coordinates. -/
def deletionGibbsWeight (E : Finset ((Σ j, V j) × (Σ j, V j)))
    (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ) (u : (j : J) → V j → X) : ℝ :=
  (∏ a : Σ j, V j, f a.1 a.2 (u a.1 a.2)) *
    ∏ e ∈ E, H (u e.1.1 e.1.2) (u e.2.1 e.2.2)

/-- Exclusion edges joining distinct blocks. -/
def deletionCrossBlockEdges (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    Finset ((Σ j, V j) × (Σ j, V j)) := by
  classical
  exact E.filter fun e ↦ ¬ e.1.1 = e.2.1

/-- Removing cross-block exclusions divides out the same factor for the
original weight and either tilt. -/
theorem deletionGibbsWeight_eq_separated_mul_removed
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) :
    deletionGibbsWeight E f H u =
      deletionSeparatedGibbsWeight E f H u *
        ∏ e ∈ deletionCrossBlockEdges E, H (u e.1.1 e.1.2) (u e.2.1 e.2.2) := by
  classical
  unfold deletionGibbsWeight deletionSeparatedGibbsWeight deletionSeparatedEdges deletionCrossBlockEdges
  rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not]

/-- The pointwise ratio of tilted to original weight is unchanged on the
original support by deleting the cross-block edges. -/
theorem deletionGibbsWeight_div_eq_separated
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) (hu : deletionGibbsWeight E f H u ≠ 0) :
    deletionGibbsWeight E g H u / deletionGibbsWeight E f H u =
      deletionSeparatedGibbsWeight E g H u / deletionSeparatedGibbsWeight E f H u := by
  classical
  rw [deletionGibbsWeight_eq_separated_mul_removed] at hu
  simp only [deletionGibbsWeight_eq_separated_mul_removed]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hu)

variable [DecidableEq J] [MeasurableSpace X]

/-- The overlap integrand relative to the unweighted reference measure. -/
def deletionGibbsOverlapIntegrand
    (μ : (j : J) → Measure (V j → X)) (A B : Finset J)
    (F G₁ G₂ : ((j : J) → V j → X) → ℝ) (u : (j : J) → V j → X) : ℝ :=
  deletionNormalizedDensity (Measure.pi μ) F u *
    deletionSectionLikelihood μ A F G₁ u * deletionSectionLikelihood μ B F G₂ u

omit [∀ j, Fintype (V j)] in
/-- Integrating the overlap integrand against the reference measure is
the expectation of the two section likelihoods under the Gibbs law. -/
theorem integral_deletionGibbsOverlapIntegrand_eq_integral_withDensity
    (μ : (j : J) → Measure (V j → X)) (A B : Finset J)
    {F G₁ G₂ : ((j : J) → V j → X) → ℝ} (hF : Measurable F) (hF₀ : ∀ u, 0 ≤ F u) :
    let π := (Measure.pi μ).withDensity
      (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity (Measure.pi μ) F u))
    (∫ u, deletionGibbsOverlapIntegrand μ A B F G₁ G₂ u ∂Measure.pi μ) =
      ∫ u, deletionSectionLikelihood μ A F G₁ u * deletionSectionLikelihood μ B F G₂ u ∂π := by
  intro π
  have hMeas : Measurable (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity (Measure.pi μ) F u)) :=
    (hF.div_const _).ennreal_ofReal
  dsimp only [π]
  rw [integral_withDensity_eq_integral_toReal_smul hMeas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    have hu : 0 ≤ deletionNormalizedDensity (Measure.pi μ) F u :=
      div_nonneg (hF₀ u) (integral_nonneg hF₀)
    simp only [ENNReal.toReal_ofReal hu, smul_eq_mul, deletionGibbsOverlapIntegrand, mul_assoc])

/-- The overlap integrand for a single separated block. -/
def deletionBlockOverlapIntegrand
    (μ : Measure X) (f g₁ g₂ : X → ℝ) (u : X) : ℝ :=
  deletionNormalizedDensity μ f u * deletionConditionalLikelihood μ f g₁ u *
    deletionConditionalLikelihood μ f g₂ u

private theorem deletionGibbsOverlapIntegrand_separated_eq_prod
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)] (A B : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ)
    (h₁ : ∀ j ∉ A, ∀ a, g₁ j a = f j a) (h₂ : ∀ j ∉ B, ∀ a, g₂ j a = f j a)
    (hPart : ∀ j, (∫ x, deletionGibbsBlockWeight E f H j x ∂μ j) ≠ 0)
    (u : (j : J) → V j → X) :
    deletionGibbsOverlapIntegrand μ A B
        (deletionSeparatedGibbsWeight E f H) (deletionSeparatedGibbsWeight E g₁ H)
        (deletionSeparatedGibbsWeight E g₂ H) u =
      ∏ j, deletionBlockOverlapIntegrand (μ j) (deletionGibbsBlockWeight E f H j)
        (deletionGibbsBlockWeight E g₁ H j) (deletionGibbsBlockWeight E g₂ H j) (u j) := by
  unfold deletionBlockOverlapIntegrand
  let F := deletionSeparatedGibbsWeight E f H
  by_cases hu : F u = 0
  · change deletionSeparatedGibbsWeight E f H u = 0 at hu
    simp only [deletionGibbsOverlapIntegrand, Finset.prod_mul_distrib,
      ← deletionSeparatedGibbs_normalized_eq_prod]
    simp [deletionNormalizedDensity, hu]
  · have hProd : (∏ j, deletionGibbsBlockWeight E f H j (u j)) ≠ 0 := by
      simpa only [F, deletionSeparatedGibbsWeight_eq_prod] using hu
    have hEq (S : Finset J) (g : (j : J) → V j → X → ℝ)
        (hg : ∀ j ∉ S, ∀ a, g j a = f j a) :
        deletionSectionLikelihood μ S F (deletionSeparatedGibbsWeight E g H) u =
          deletionConditionalLikelihood (Measure.pi μ) F (deletionSeparatedGibbsWeight E g H) u := by
      have hWeight (w : (j : J) → V j → X → ℝ) :
          deletionSeparatedGibbsWeight E w H =
            fun x ↦ ∏ j, deletionGibbsBlockWeight E w H j (x j) :=
        funext (deletionSeparatedGibbsWeight_eq_prod E w H)
      dsimp only [F]
      rw [hWeight f, hWeight g]
      refine deletionSectionLikelihood_prod_of_outside_eq μ S _ _ ?_ (fun j _ ↦ hPart j) u hProd
      intro j hj
      have hfg : g j = f j := funext (hg j hj)
      unfold deletionGibbsBlockWeight
      rw [hfg]
    rw [deletionGibbsOverlapIntegrand, hEq A g₁ h₁, hEq B g₂ h₂,
      deletionSeparatedGibbs_normalized_eq_prod, deletionSeparatedGibbs_likelihood_eq_prod,
      deletionSeparatedGibbs_likelihood_eq_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The enlarged overlap of two conditional updates is the product of their
block overlaps, even when each update keeps the other blocks fixed. -/
theorem integral_deletionGibbsOverlapIntegrand_separated
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)] (A B : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ)
    (h₁ : ∀ j ∉ A, ∀ a, g₁ j a = f j a) (h₂ : ∀ j ∉ B, ∀ a, g₂ j a = f j a)
    (hPart : ∀ j, (∫ x, deletionGibbsBlockWeight E f H j x ∂μ j) ≠ 0) :
    (∫ u, deletionGibbsOverlapIntegrand μ A B
        (deletionSeparatedGibbsWeight E f H) (deletionSeparatedGibbsWeight E g₁ H)
        (deletionSeparatedGibbsWeight E g₂ H) u ∂Measure.pi μ) =
      ∏ j, ∫ u, deletionBlockOverlapIntegrand (μ j) (deletionGibbsBlockWeight E f H j)
        (deletionGibbsBlockWeight E g₁ H j) (deletionGibbsBlockWeight E g₂ H j) u ∂μ j := by
  simp_rw [deletionGibbsOverlapIntegrand_separated_eq_prod μ A B E f g₁ g₂ H h₁ h₂ hPart]
  exact integral_fintype_prod_eq_prod (μ := μ) fun j ↦
    deletionBlockOverlapIntegrand (μ j) (deletionGibbsBlockWeight E f H j)
      (deletionGibbsBlockWeight E g₁ H j) (deletionGibbsBlockWeight E g₂ H j)

end
end BoseEinstein

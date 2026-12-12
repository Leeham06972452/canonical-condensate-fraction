import BoseEinstein.DeletionTransportRouteLabelLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The likelihood mixture under independent site-label sampling -/

namespace BoseEinstein

open Finset MeasureTheory

noncomputable section

variable {J A Ω : Type*} [Fintype J] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Ω]

/-- The real mass of a particular assignment under the individual
site-label draws. Unused sites can carry any probability law. -/
def deletionLabelAssignmentMass (p : J → Measure A) (a : J → A) : ℝ :=
  (Measure.pi p).real {a}

private def deletionAssignmentPair : ((J → A) × (J → A)) ≃ (J → A × A) where
  toFun p j := (p.1 j, p.2 j)
  invFun z := (fun j ↦ (z j).1, fun j ↦ (z j).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [MeasurableSingletonClass A] in
/-- The joint law in paired coordinates assigns a pair of assignments
exactly the product of their separate assignment masses. -/
theorem deletionLabelAssignmentMass_pair (μ ν : J → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] (a b : J → A) :
    (Measure.pi fun j ↦ (μ j).prod (ν j)).real {fun j ↦ (a j, b j)} =
      deletionLabelAssignmentMass μ a * deletionLabelAssignmentMass ν b := by
  have hSingleton (i : J) :
      ({(a i, b i)} : Set (A × A)) = ({a i} : Set A) ×ˢ ({b i} : Set A) := by
    ext p
    simp
  simp only [deletionLabelAssignmentMass, measureReal_def, Measure.pi_singleton,
    hSingleton, Measure.prod_prod, Finset.prod_mul_distrib, ENNReal.toReal_mul]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem deletionLabelAssignmentMass_nonneg (μ : J → Measure A) (a : J → A) :
    0 ≤ deletionLabelAssignmentMass μ a :=
  measureReal_nonneg

variable [DecidableEq J]

theorem sum_deletionLabelAssignmentMass (μ : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] :
    ∑ a, deletionLabelAssignmentMass μ a = 1 := by
  classical
  have h := integral_fintype (μ := Measure.pi μ) (integrable_const (1 : ℝ))
  simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one,
    deletionLabelAssignmentMass] using h.symm

/-- The label-averaged likelihood for one fixed route. -/
def deletionSampledLabelLikelihood (μ : J → Measure A) (R : (J → A) → Ω → ℝ) : Ω → ℝ :=
  averagedDeletionLikelihood Finset.univ (deletionLabelAssignmentMass μ) R

theorem integral_deletionSampledLabelLikelihood (μ : J → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] {π : Measure Ω} (R : (J → A) → Ω → ℝ)
    (hInt : ∀ a, Integrable (R a) π) (hMean : ∀ a, ∫ u, R a u ∂π = 1) :
    (∫ u, deletionSampledLabelLikelihood μ R u ∂π) = 1 :=
  averagedDeletionLikelihood_mean_one _ _ R (sum_deletionLabelAssignmentMass μ)
    (fun a _ ↦ hInt a) (fun a _ ↦ hMean a)

omit [MeasurableSingletonClass A] in
theorem integrable_deletionSampledLabelLikelihood (μ : J → Measure A)
    {π : Measure Ω} (R : (J → A) → Ω → ℝ) (hInt : ∀ a, Integrable (R a) π) :
    Integrable (deletionSampledLabelLikelihood μ R) π :=
  integrable_finsetSum _ fun a _ ↦ (hInt a).const_mul _

omit [MeasurableSingletonClass A] in
theorem integrable_deletionSampledLabelLikelihood_pair (μ ν : J → Measure A)
    {π : Measure Ω} (R T : (J → A) → Ω → ℝ)
    (hPair : ∀ a b, Integrable (fun u ↦ R a u * T b u) π) :
    Integrable (fun u ↦ deletionSampledLabelLikelihood μ R u * deletionSampledLabelLikelihood ν T u) π := by
  classical
  have hPoint (u : Ω) :
      deletionSampledLabelLikelihood μ R u * deletionSampledLabelLikelihood ν T u =
        ∑ a, ∑ b, (deletionLabelAssignmentMass μ a * deletionLabelAssignmentMass ν b) *
          (R a u * T b u) := by
    unfold deletionSampledLabelLikelihood averagedDeletionLikelihood
    rw [sum_mul]
    exact sum_congr rfl fun a _ ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun b _ ↦ by ring
  simp_rw [hPoint]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hPair a b).const_mul _

/-- The overlap of two label-averaged likelihoods is the expected overlap
of the two underlying independent site-label draws. -/
theorem integral_deletionSampledLabelLikelihood_pair (μ ν : J → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    {π : Measure Ω} (R T : (J → A) → Ω → ℝ)
    (hPair : ∀ a b, Integrable (fun u ↦ R a u * T b u) π) :
    (∫ u, deletionSampledLabelLikelihood μ R u * deletionSampledLabelLikelihood ν T u ∂π) =
      ∫ z, (∫ u, R (fun j ↦ (z j).1) u * T (fun j ↦ (z j).2) u ∂π)
        ∂Measure.pi (fun j ↦ (μ j).prod (ν j)) := by
  classical
  unfold deletionSampledLabelLikelihood
  rw [integral_averagedDeletionLikelihood_mul_eq _ _ _ _ _ _ (fun a _ b _ ↦ hPair a b)]
  have hInt : Integrable (fun z : J → A × A ↦
      ∫ u, R (fun j ↦ (z j).1) u * T (fun j ↦ (z j).2) u ∂π)
      (Measure.pi fun j ↦ (μ j).prod (ν j)) := Integrable.of_finite
  rw [integral_fintype hInt]
  simp only [smul_eq_mul]
  rw [← (deletionAssignmentPair (J := J) (A := A)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [show (Measure.pi (fun j ↦ (μ j).prod (ν j))).real
      {(deletionAssignmentPair (J := J) (A := A)) (a, b)} =
      deletionLabelAssignmentMass μ a * deletionLabelAssignmentMass ν b from
    deletionLabelAssignmentMass_pair μ ν a b]
  rfl

variable [DecidableEq A]

/-- Site-label atom bounds price each coincident noninitial label, leaving
an exponent that depends only on the encounter count of the two routes. -/
theorem integral_deletionSampledLabelLikelihood_pair_le (μ ν : J → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    {π : Measure Ω} (R T : (J → A) → Ω → ℝ)
    (hPair : ∀ a b, Integrable (fun u ↦ R a u * T b u) π)
    (P Q : Finset J) (initial : J) (hInitial : initial ∈ P) (home : A → J)
    {q G c : ℝ} (hq : 0 ≤ q) (hG : 1 ≤ G) {N : ℕ} (hCard : ((P ∩ Q).erase initial).card ≤ N)
    (hAtom : ∀ j ∈ (P ∩ Q).erase initial, ∀ a, (ν j).real {a} ≤ q) :
    let ρ := Measure.pi fun j ↦ (μ j).prod (ν j)
    (∀ᵐ z ∂ρ, (∀ j ∈ P, home (z j).1 = j) ∧ (∀ j ∈ Q, home (z j).2 = j)) →
    (∀ᵐ z ∂ρ, (∫ u, R (fun j ↦ (z j).1) u * T (fun j ↦ (z j).2) u ∂π) ≤
      Real.exp (c * N) *
        G ^ ((P.image (fun j ↦ (z j).1) ∩ Q.image (fun j ↦ (z j).2)).erase (z initial).1).card) →
    (∫ u, deletionSampledLabelLikelihood μ R u * deletionSampledLabelLikelihood ν T u ∂π) ≤
      Real.exp ((c + q * (G - 1)) * N) := by
  intro ρ hHome hOverlap
  rw [integral_deletionSampledLabelLikelihood_pair μ ν R T hPair]
  exact labelAveragedDeletionOverlap_le_of_routeChoices μ ν P Q initial hInitial home
    hq hG hCard hAtom hHome hOverlap

end
end BoseEinstein

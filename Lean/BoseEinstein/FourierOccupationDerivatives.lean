import BoseEinstein.FourierCoordinateMoments
import BoseEinstein.FockModeControl

/-!
# Assignments, occupations and cutoffs for finite Fourier waves
-/

namespace BoseEinstein

open Function MeasureTheory
open scoped Classical

noncomputable section

/-- A one-body observable on an assignment equals its value on the
corresponding occupation. -/
theorem occupationGapEnergy_assignment {N : ℕ} (g : Mode → ℝ) (k : ModeAssignment N) :
    occupationGapEnergy g (assignmentOccupation k).counts = ∑ i, g (k i) := by
  let F : Multiset Mode →+ ℝ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)
  have hA : F (assignmentOccupation k).counts.toMultiset = ∑ i, g (k i) := by
    change ((assignmentOccupation k).counts.toMultiset.map g).sum = _
    simp only [assignmentOccupation, Multiset.toFinsupp_toMultiset, ← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [← hA]
  unfold occupationGapEnergy
  rw [Finsupp.toMultiset_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [map_nsmul]
  simp [F, nsmul_eq_mul]

/-- The spectral expectation restricted to a finite set of assignments. -/
def finiteFourierOccupationExpectation (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (g : Mode → ℝ) : ℝ :=
  ∑ k ∈ S, ‖c k‖ ^ 2 * occupationGapEnergy g (assignmentOccupation k).counts

theorem finiteFourierOccupationExpectation_const_mul (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (a : ℝ) (g : Mode → ℝ) :
    finiteFourierOccupationExpectation b S c (fun k ↦ a * g k) =
      a * finiteFourierOccupationExpectation b S c g := by
  unfold finiteFourierOccupationExpectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ by rw [occupationGapEnergy_const_mul, mul_left_comm])

theorem finiteFourierOccupationExpectation_nonneg (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (g : Mode → ℝ) (hg : ∀ k, 0 ≤ g k) :
    0 ≤ finiteFourierOccupationExpectation b S c g := by
  unfold finiteFourierOccupationExpectation
  exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (sq_nonneg _) (occupationGapEnergy_nonneg hg _))

/-- Keeping the modes of one selected position that satisfy a predicate
amounts to filtering the one-position coefficients of the polynomial. -/
def filteredPositionFourierPolynomial (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (keep : Mode → Prop) (i : Fin b.particles) : Configuration b → ℂ :=
  configurationFourierPolynomial b S (fun k ↦ if keep (k i) then c k else 0)

theorem configurationFourierPolynomial_filter_add (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (keep : Mode → Prop) (i : Fin b.particles) (X : Configuration b) :
    configurationFourierPolynomial b S c X =
      filteredPositionFourierPolynomial b S c keep i X +
        filteredPositionFourierPolynomial b S c (fun k ↦ ¬ keep k) i X := by
  simp only [filteredPositionFourierPolynomial, configurationFourierPolynomial, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ ↦ by by_cases hk : keep (k i) <;> simp [hk])

theorem sum_filteredPositionDerivativeSq_le_occupation (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (keep : Mode → Prop) (m : ℕ) :
    (∑ i, ∫ X, ‖configurationPositionIteratedDerivative b i m
      (filteredPositionFourierPolynomial b S c keep i) X‖ ^ 2) ≤
      (3 : ℝ) ^ m * finiteFourierOccupationExpectation b S c
        (fun k ↦ if keep k then momentumNorm b.side k ^ (2 * m) else 0) := by
  have hOne (i : Fin b.particles) : (∫ X, ‖configurationPositionIteratedDerivative b i m
      (filteredPositionFourierPolynomial b S c keep i) X‖ ^ 2) ≤
      (3 : ℝ) ^ m * ∑ k ∈ S, ‖c k‖ ^ 2 * (if keep (k i) then momentumNorm b.side (k i) ^ (2 * m) else 0) := by
    have h := integral_configurationPositionIteratedDerivative_polynomial_le b i m S
      (fun k ↦ if keep (k i) then c k else 0)
    refine h.trans_eq (congrArg ((3 : ℝ) ^ m * ·) (Finset.sum_congr rfl (fun k _ ↦ ?_)))
    by_cases hk : keep (k i) <;> simp [hk]
  refine (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.particles))) (fun i _ ↦ hOne i)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  unfold finiteFourierOccupationExpectation
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [occupationGapEnergy_assignment, Finset.mul_sum]

theorem sum_filteredHighDerivativeSq_le_occupation (b : Box) (P : ℝ)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    (∑ i, ∫ X, ‖configurationPositionIteratedDerivative b i 1
      (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm b.side k) i) X‖ ^ 2) ≤
      (3 / rescaledKineticCoefficient) *
        finiteFourierOccupationExpectation b S c (highMomentumKinetic b.side P) := by
  have h := sum_filteredPositionDerivativeSq_le_occupation b S c (fun k ↦ P < momentumNorm b.side k) 1
  let g (k : Mode) := if P < momentumNorm b.side k then momentumNorm b.side k ^ 2 else 0
  have hEq : highMomentumKinetic b.side P = fun k ↦ rescaledKineticCoefficient * g k := by
    funext k
    simp only [highMomentumKinetic, g]
    split <;> simp
  calc
    _ ≤ 3 * finiteFourierOccupationExpectation b S c g := by
      simpa only [pow_one, Nat.mul_one] using h
    _ = _ := by
      rw [hEq, finiteFourierOccupationExpectation_const_mul]
      field_simp [rescaledKineticCoefficient_pos.ne']

theorem sum_filteredLowDerivativeSq_le_occupation (b : Box) (P : ℝ)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) (j : ℕ) :
    (∑ i, ∫ X, ‖configurationPositionIteratedDerivative b i (j + 1)
      (filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm b.side k ≤ P) i) X‖ ^ 2) ≤
      (3 : ℝ) ^ (j + 1) * finiteFourierOccupationExpectation b S c (lowMomentumMoment b.side P j) := by
  have h := sum_filteredPositionDerivativeSq_le_occupation b S c (fun k ↦ momentumNorm b.side k ≤ P) (j + 1)
  rw [show 2 * (j + 1) = 2 + 2 * j by omega] at h
  exact h

end
end BoseEinstein

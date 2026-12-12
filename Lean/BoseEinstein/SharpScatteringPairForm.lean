import BoseEinstein.BosonicInteraction
import BoseEinstein.FourierOccupationDerivatives
import BoseEinstein.LocalCellSliceIntegral
import BoseEinstein.TorusFourierPositionSlice

/-!
# Exact form terms for isolated scattering balls

The kinetic term is the sum of squared Cartesian derivatives of the
high-frequency one-coordinate slices, with its physical normalization.
The ordered potential terms each carry half the pair energy.
-/

namespace BoseEinstein

open Filter Function MeasureTheory
open scoped Classical ContDiff

noncomputable section

/-- The Cartesian derivative in direction `d` of the `i`-th position. -/
def scatteringCartesianDerivative (b : Box) (i : Fin b.particles) (d : Fin 3)
    (ψ : Configuration b → ℂ) (X : Configuration b) : ℂ :=
  configurationPositionIteratedDerivative b i 1 ψ X (fun _ ↦ Pi.single d (1 : ℝ))

theorem scatteringCartesianDerivative_polynomial (b : Box) (i : Fin b.particles) (d : Fin 3)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ)
    (X : Configuration b) :
    scatteringCartesianDerivative b i d (configurationFourierPolynomial b S c) X =
      configurationFourierPolynomial b S (fun k ↦ c k * kineticFactor b k (i, d)) X := by
  simpa only [scatteringCartesianDerivative, Fin.prod_univ_one] using
    configurationPositionIteratedDerivative_polynomial_coordinates b i 1 S c (fun _ ↦ d) X

theorem integrable_norm_sq_scatteringCartesianDerivative_polynomial
    (b : Box) (i : Fin b.particles) (d : Fin 3)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    Integrable (fun X ↦ ‖scatteringCartesianDerivative b i d
      (configurationFourierPolynomial b S c) X‖ ^ 2) := by
  simp_rw [scatteringCartesianDerivative_polynomial]
  exact ((continuous_configurationFourierPolynomial b S _).norm.pow 2).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))

private theorem sum_norm_sq_kineticFactor (b : Box) (k : ModeAssignment b.particles)
    (i : Fin b.particles) :
    (∑ d : Fin 3, ‖kineticFactor b k (i, d)‖ ^ 2) = momentumNorm b.side (k i) ^ 2 := by
  rw [momentumNorm_sq_eq_sum]
  simp only [kineticFactor, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs]
  simp_rw [← abs_mul, sq_abs]

/-- Integrating the physical high-frequency gradient gives the exact
high-momentum kinetic occupation expectation. -/
theorem sum_scatteringCartesianDerivative_high_eq_kinetic (b : Box) (P : ℝ)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    (∑ i, ∫ X, rescaledKineticCoefficient * ∑ d,
      ‖scatteringCartesianDerivative b i d
        (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm b.side k) i) X‖ ^ 2) =
      finiteFourierOccupationExpectation b S c (highMomentumKinetic b.side P) := by
  let cHi (i : Fin b.particles) (k : ModeAssignment b.particles) :=
    if P < momentumNorm b.side (k i) then c k else 0
  let g (i : Fin b.particles) (d : Fin 3) :=
    configurationFourierPolynomial b S (fun k ↦ cHi i k * kineticFactor b k (i, d))
  have hInt (i : Fin b.particles) (d : Fin 3) : Integrable (fun X ↦ ‖g i d X‖ ^ 2) :=
    ((continuous_configurationFourierPolynomial b S _).norm.pow 2).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
  have hOne (i : Fin b.particles) :
      (∫ X, rescaledKineticCoefficient * ∑ d, ‖g i d X‖ ^ 2) =
        ∑ k ∈ S, ‖c k‖ ^ 2 * highMomentumKinetic b.side P (k i) := by
    rw [integral_const_mul, integral_finsetSum _ (fun d _ ↦ hInt i d)]
    simp only [g, integral_norm_sq_configurationFourierPolynomial, norm_mul, mul_pow]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [← Finset.mul_sum, sum_norm_sq_kineticFactor]
    by_cases h : P < momentumNorm b.side (k i)
    · simp only [cHi, highMomentumKinetic, h, ite_true]
      ring
    · simp [cHi, highMomentumKinetic, h]
  simp_rw [filteredPositionFourierPolynomial, scatteringCartesianDerivative_polynomial]
  change (∑ i, ∫ X, rescaledKineticCoefficient * ∑ d, ‖g i d X‖ ^ 2) = _
  simp only [hOne, finiteFourierOccupationExpectation, occupationGapEnergy_assignment]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ ↦ (Finset.mul_sum _ _ _).symm)

/-- The high-wave kinetic density integrated in the same ordered particle
slices as the local scattering estimate. -/
theorem sum_scatteringCartesianDerivative_high_slices_eq_kinetic (L : SideLength) {n : ℕ}
    (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ) :
    let b := localTorusSliceBox L n
    (∑ i : Fin (n + 1), ∫ Y : Fin n → Torus L, ∫ x : Torus L,
      rescaledKineticCoefficient * ∑ d,
      ‖scatteringCartesianDerivative b i d
        (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i)
        (i.insertNth x Y)‖ ^ 2) =
      finiteFourierOccupationExpectation b S c (highMomentumKinetic L P) := by
  let b := localTorusSliceBox L n
  let H (i : Fin (n + 1)) := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
  let K (i : Fin (n + 1)) (X : Configuration b) :=
    rescaledKineticCoefficient * ∑ d, ‖scatteringCartesianDerivative b i d (H i) X‖ ^ 2
  have hInt (i : Fin (n + 1)) : Integrable (K i) :=
    (integrable_finsetSum _ fun d _ ↦ integrable_norm_sq_scatteringCartesianDerivative_polynomial
      b i d S _).const_mul _
  change (∑ i : Fin (n + 1), ∫ Y : Fin n → Torus L, ∫ x : Torus L, K i (i.insertNth x Y)) = _
  calc
    _ = ∑ i : Fin (n + 1), ∫ X, K i X := Finset.sum_congr rfl fun i _ ↦
      (localCell_integral_insertNth i (K i) (hInt i)).1.symm
    _ = _ := sum_scatteringCartesianDerivative_high_eq_kinetic b P S c

/-- Every unordered interaction is recovered from the two oriented
copies, with a factor `1/2` multiplying each copy. -/
theorem pairEnergy_mul_sq_eq_scatteringOrdered (b : Box) (v : BoundedRepulsion)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 =
      ∑ i : Fin b.particles, ∑ j : Fin b.particles,
        if i ≠ j then (v.periodize b.side (X i - X j) / 2) * ‖ψ X‖ ^ 2 else 0 := by
  have hTerm (i j : Fin b.particles) :
      (if i ≠ j then (v.periodize b.side (X i - X j) / 2) * ‖ψ X‖ ^ 2 else 0) =
        (‖ψ X‖ ^ 2 / 2) * (if i ≠ j then v.periodize b.side (X i - X j) else 0) := by
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
  simp_rw [hTerm, ← Finset.mul_sum]
  rw [← twice_boundedPairEnergy]
  ring

/-- Integrating over the remaining labels and over the distinguished
position gives the interaction form, with every directed term halved. -/
theorem integral_pairEnergy_mul_sq_eq_scatteringSlices (L : SideLength) {n : ℕ}
    (v : BoundedRepulsion) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : Integrable (fun X ↦ ‖ψ X‖ ^ 2)) :
    (∫ X, (Interaction.bounded v).pairEnergy (localTorusSliceBox L n) X * ‖ψ X‖ ^ 2) =
      ∑ i : Fin (n + 1), ∫ Y : Fin n → Torus L, ∫ x : Torus L,
        ∑ j : Fin n, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2 := by
  let b := localTorusSliceBox L n
  let Q (i j : Fin (n + 1)) (X : Configuration b) :=
    v.periodize L (X i - X j) / 2 * ‖ψ X‖ ^ 2
  have hInt (i j : Fin (n + 1)) : Integrable (Q i j) := by
    obtain ⟨C, _, hC⟩ := v.periodize_bounded L
    have hMeas : Measurable (fun X : Configuration b ↦ v.periodize L (X i - X j) / 2) :=
      ((v.measurable_periodize L).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).div_const _
    refine (hψ.const_mul (C / 2)).mono' (hMeas.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
      (Eventually.of_forall fun X ↦ ?_)
    have hPos : 0 ≤ v.periodize L (X i - X j) / 2 := by
      exact div_nonneg (v.periodize_nonneg L _) (by norm_num)
    dsimp only [Q]
    rw [Real.norm_of_nonneg (mul_nonneg hPos (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC _) (by norm_num)) (sq_nonneg _)
  have hOrdered (X : Configuration b) :
      (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin n, Q i (i.succAbove j) X := by
    rw [pairEnergy_mul_sq_eq_scatteringOrdered]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Fin.sum_univ_succAbove _ i]
    have hne (j : Fin n) : i ≠ i.succAbove j := (Fin.succAbove_ne _ _).symm
    simp [Q, hne, b, localTorusSliceBox]
  simp only [b] at hOrdered
  simp_rw [hOrdered]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i (i.succAbove j)))]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hF := (localCell_integral_insertNth i (fun X ↦ ∑ j, Q i (i.succAbove j) X)
    (integrable_finsetSum _ (fun j _ ↦ hInt i (i.succAbove j)))).1
  simp only [Q, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hF ⊢
  exact hF

end
end BoseEinstein

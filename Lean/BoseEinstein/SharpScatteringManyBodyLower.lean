import BoseEinstein.SharpScatteringPairFormSlice
import BoseEinstein.SharpScatteringErrorAbsorptionEnergy

/-!
# Assembly of the sharp scattering estimate over particle slices

The distinguished coordinate is integrated into each physical energy term.
The remaining configuration is integrated using the same product measure
as the bounded-potential interaction form.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Classical

noncomputable section

/-- The kinetic energy in the distinguished position on a fixed bath. -/
def torusScatteringSliceKinetic (L : SideLength) {n : ℕ} (P : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
    (i : Fin (n + 1)) (Y : Fin n → Torus L) : ℝ :=
  let b := localTorusSliceBox L n
  ∫ x : Torus L, rescaledKineticCoefficient * ∑ d,
    ‖scatteringCartesianDerivative b i d
      (filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i)
      (i.insertNth x Y)‖ ^ 2

/-- The full ordered potential contribution of the distinguished position.
Each orientation carries one half of the pair energy. -/
def torusScatteringSlicePotential (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ) (i : Fin (n + 1)) (Y : Fin n → Torus L) : ℝ :=
  ∫ x : Torus L, ∑ j : Fin n, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2

theorem integrable_torusScatteringSliceKinetic (L : SideLength) {n : ℕ} (P : ℝ)
    (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ) (i : Fin (n + 1)) :
    Integrable (torusScatteringSliceKinetic L P S c i) := by
  let b := localTorusSliceBox L n
  let H := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
  let K (X : Configuration b) := rescaledKineticCoefficient * ∑ d,
    ‖scatteringCartesianDerivative b i d H X‖ ^ 2
  have hK : Integrable K :=
    (integrable_finsetSum _ fun d _ ↦ integrable_norm_sq_scatteringCartesianDerivative_polynomial
      b i d S _).const_mul _
  exact (localCell_integral_insertNth i K hK).2

theorem integrable_torusScatteringSlicePotential (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ) (hψ : Integrable (fun X ↦ ‖ψ X‖ ^ 2))
    (i : Fin (n + 1)) : Integrable (torusScatteringSlicePotential L v ψ i) := by
  let b := localTorusSliceBox L n
  let Q (j : Fin n) (X : Configuration b) :=
    v.periodize L (X i - X (i.succAbove j)) / 2 * ‖ψ X‖ ^ 2
  obtain ⟨C, _, hC⟩ := v.periodize_bounded L
  have hInt (j : Fin n) : Integrable (Q j) := by
    have hMeas : Measurable (fun X : Configuration b ↦ v.periodize L (X i - X (i.succAbove j)) / 2) :=
      ((v.measurable_periodize L).comp ((measurable_pi_apply i).sub
        (measurable_pi_apply (i.succAbove j)))).div_const _
    refine (hψ.const_mul (C / 2)).mono' (hMeas.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
      (Eventually.of_forall fun X ↦ ?_)
    have hPos := div_nonneg (v.periodize_nonneg L (X i - X (i.succAbove j))) (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [Q]
    rw [Real.norm_of_nonneg (mul_nonneg hPos (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC _) (by norm_num)) (sq_nonneg _)
  have h := (localCell_integral_insertNth i (fun X ↦ ∑ j, Q j X)
    (integrable_finsetSum _ (fun j _ ↦ hInt j))).2
  simp only [Q, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
  exact h

/-- A section-wise scattering estimate with integrable errors gives the
corresponding estimate in the physical quadratic forms. -/
theorem sharpScattering_manyBody_of_slice (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
    (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
    {ε κ : ℝ} (A E : Fin (n + 1) → (Fin n → Torus L) → ℝ)
    (hA : ∀ i, Integrable (A i)) (hE : ∀ i, Integrable (E i))
    (hSlice : ∀ i, ∀ᵐ Y ∂(volume : Measure (Fin n → Torus L)),
      κ * A i Y - E i Y ≤ (1 - ε) * torusScatteringSliceKinetic L P S c i Y +
        torusScatteringSlicePotential L v (configurationFourierPolynomial (localTorusSliceBox L n) S c) i Y) :
    let b := localTorusSliceBox L n
    let ψ := configurationFourierPolynomial b S c
    κ * (∑ i, ∫ Y, A i Y) - (∑ i, ∫ Y, E i Y) ≤
      (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic L P) +
        ∫ X, (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 := by
  let b := localTorusSliceBox L n
  let ψ := configurationFourierPolynomial b S c
  have hψ : Integrable (fun X ↦ ‖ψ X‖ ^ 2) :=
    ((continuous_configurationFourierPolynomial b S c).norm.pow 2).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
  have hInt (i : Fin (n + 1)) :
      κ * (∫ Y, A i Y) - (∫ Y, E i Y) ≤
        (1 - ε) * (∫ Y, torusScatteringSliceKinetic L P S c i Y) +
          ∫ Y, torusScatteringSlicePotential L v ψ i Y := by
    have hK := integrable_torusScatteringSliceKinetic L P S c i
    have hV := integrable_torusScatteringSlicePotential L v ψ hψ i
    have h := integral_mono_ae ((hA i).const_mul κ |>.sub (hE i))
      ((hK.const_mul (1 - ε)).add hV) (hSlice i)
    change (∫ Y, κ * A i Y - E i Y) ≤
      ∫ Y, (1 - ε) * torusScatteringSliceKinetic L P S c i Y +
        torusScatteringSlicePotential L v ψ i Y at h
    simpa only [integral_sub ((hA i).const_mul κ) (hE i), integral_add (hK.const_mul (1 - ε)) hV,
      integral_const_mul] using h
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hInt i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  have hV := integral_pairEnergy_mul_sq_eq_scatteringSlices L v ψ hψ
  have hK := sum_scatteringCartesianDerivative_high_slices_eq_kinetic L P S c
  change (∑ i, ∫ Y, torusScatteringSliceKinetic L P S c i Y) = _ at hK
  change _ = ∑ i, ∫ Y, torusScatteringSlicePotential L v ψ i Y at hV
  rw [hK, ← hV] at hSum
  exact hSum

/-- The Sobolev replacement error can be integrated before bounding the
global low-momentum moments. -/
theorem sharpScattering_manyBody_of_slice_moments (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
    (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
    {ε C q a l G H : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 ≤ C) (hq : 0 ≤ q) (ha : 0 ≤ a) (hl : 0 < l)
    (A D₁ D₂ : Fin (n + 1) → (Fin n → Torus L) → ℝ)
    (hA : ∀ i, Integrable (A i)) (hD₁ : ∀ i, Integrable (D₁ i)) (hD₂ : ∀ i, Integrable (D₂ i))
    (hG : (∑ i, ∫ Y, D₁ i Y) ≤ G) (hH : (∑ i, ∫ Y, D₂ i Y) ≤ H)
    (hSlice : ∀ i, ∀ᵐ Y ∂(volume : Measure (Fin n → Torus L)),
      (1 - ε) ^ 2 * a * A i Y - sharpScatteringReplacementError ε C q v.range a l (D₁ i Y) (D₂ i Y) ≤
        (1 - ε) * torusScatteringSliceKinetic L P S c i Y +
          torusScatteringSlicePotential L v (configurationFourierPolynomial (localTorusSliceBox L n) S c) i Y) :
    let b := localTorusSliceBox L n
    let ψ := configurationFourierPolynomial b S c
    (1 - ε) ^ 2 * a * (∑ i, ∫ Y, A i Y) - sharpScatteringReplacementError ε C q v.range a l G H ≤
      (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic L P) +
        ∫ X, (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 := by
  let R₁ := (1 - ε) / ε * (q * v.range ^ 2 * (C / l ^ 3))
  let R₂ := (1 - ε) / ε * ((1 - ε) * a * l ^ 4 * (C / l ^ 3))
  have hε' : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hε₀ : 0 < ε := hε.1
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  have hError (G' H' : ℝ) : sharpScatteringReplacementError ε C q v.range a l G' H' = R₁ * G' + R₂ * H' := by
    unfold sharpScatteringReplacementError R₁ R₂
    ring
  let E (i : Fin (n + 1)) (Y : Fin n → Torus L) := R₁ * D₁ i Y + R₂ * D₂ i Y
  have hE (i : Fin (n + 1)) : Integrable (E i) := ((hD₁ i).const_mul R₁).add ((hD₂ i).const_mul R₂)
  have hESum : (∑ i, ∫ Y, E i Y) ≤ sharpScatteringReplacementError ε C q v.range a l G H := by
    have hEInt (i : Fin (n + 1)) : (∫ Y, E i Y) = R₁ * (∫ Y, D₁ i Y) + R₂ * (∫ Y, D₂ i Y) := by
      simp only [E, integral_add ((hD₁ i).const_mul R₁) ((hD₂ i).const_mul R₂), integral_const_mul]
    rw [hError]
    simp only [hEInt, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hG hR₁) (mul_le_mul_of_nonneg_left hH hR₂)
  have hFixed := sharpScattering_manyBody_of_slice L v P S c A E hA hE (by
    intro i
    simpa only [hError, E] using hSlice i)
  exact (sub_le_sub_left hESum _).trans hFixed

end
end BoseEinstein

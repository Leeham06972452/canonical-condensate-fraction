import BoseEinstein.LocalTorusGridBound
import BoseEinstein.LocalPhysicalPairComparison
import BoseEinstein.FourierOccupationDerivatives

/-!
# The physical grid estimate in terms of measured Fourier occupations
-/

namespace BoseEinstein

open Function MeasureTheory Set
open scoped Classical ContDiff

noncomputable section

/-- The comparison interaction restricted to pairs that share a grid cell. -/
def localTorusGridRadialPairValue (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ))
    (f : ℝ → ℝ) (u : ℝ) (i j : Fin b.particles) : Configuration b → ℝ :=
  (localTorusGridPairSupport b base l I i j).indicator (localTorusRadialPairValue b f u i j)

theorem measurable_localTorusGridRadialPairValue (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (f : ℝ → ℝ) (hf : Measurable f) (u : ℝ) (i j : Fin b.particles) :
    Measurable (localTorusGridRadialPairValue b base l I f u i j) :=
  (measurable_localTorusRadialPairValue b f hf u i j).indicator
    (measurableSet_localTorusGridPairSupport b base l I i j)

theorem localTorusGridRadialPairValue_nonneg (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ f r) (u : ℝ) (i j : Fin b.particles)
    (X : Configuration b) : 0 ≤ localTorusGridRadialPairValue b base l I f u i j X :=
  indicator_nonneg (fun Y _ ↦ localTorusRadialPairValue_nonneg b f hf u i j Y) X

theorem localTorusGridRadialPairValue_le (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ))
    (f : ℝ → ℝ) {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (u : ℝ) (i j : Fin b.particles) (X : Configuration b) :
    localTorusGridRadialPairValue b base l I f u i j X ≤ (u ^ 2)⁻¹ * M := by
  unfold localTorusGridRadialPairValue
  by_cases hX : X ∈ localTorusGridPairSupport b base l I i j
  · rw [indicator_of_mem hX]
    exact (le_abs_self _).trans (by simpa only [← Real.norm_eq_abs] using norm_localTorusRadialPairValue_le b f hM u i j X)
  · rw [indicator_of_notMem hX]
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg u)) ((norm_nonneg (f 0)).trans (hM 0))

set_option maxHeartbeats 1800000 in
/-- The smooth torus-grid estimate expressed in terms of the high kinetic
energy and the first three low momentum moments of a finite physical
Fourier wave. -/
theorem exists_localTorusMultipleGrid_polynomial_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) {n : ℕ} (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ),
      let b := localTorusSliceBox L n
      let ψ := configurationFourierPolynomial b S c
      let U i j := ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖ψ X‖ ^ 2
      let G := finiteFourierOccupationExpectation b S c
      (u / l ^ 3) * (∑ k ∈ I, ∫ X, (localMultipleCount
        (localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ) * ‖ψ X‖ ^ 2) ≤
      A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, U i j) +
        B * G (highMomentumKinetic L P) + (C * u / l) * (G (lowMomentumMoment L P 0) +
          l ^ 2 * G (lowMomentumMoment L P 1) + l ^ 4 * G (lowMomentumMoment L P 2)) := by
  obtain ⟨A, B, C, hA, hB, hC, hGrid⟩ := exists_localTorusMultipleGrid_bound f hf hf₀ hM hSupp hPos
  let κ := rescaledKineticCoefficient
  have hκ : 0 < κ := rescaledKineticCoefficient_pos
  refine ⟨A, B * (3 / κ), 27 * C, hA, mul_nonneg hB (div_nonneg (by norm_num) hκ.le),
    mul_nonneg (by norm_num) hC, ?_⟩
  intro L n base I l u hl hu hul hRad hFit P S c b ψ U G
  let high (i : Fin (n + 1)) := filteredPositionFourierPolynomial b S c (fun k ↦ P < momentumNorm L k) i
  let low (i : Fin (n + 1)) := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
  let W (i j : Fin (n + 1)) (X : Configuration b) := localTorusGridRadialPairValue b base l I f u i j X * ‖ψ X‖ ^ 2
  have hψ : Continuous ψ := continuous_configurationFourierPolynomial b S c
  have hHigh (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ high i (projectConfiguration b X)) :=
    contDiff_configurationFourierPolynomial_lift b S _
  have hLow (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ low i (projectConfiguration b X)) :=
    contDiff_configurationFourierPolynomial_lift b S _
  have hSplit (i : Fin (n + 1)) (X : Configuration b) : ψ X = high i X + low i X := by
    simpa only [not_lt, ψ, high, low] using
      configurationFourierPolynomial_filter_add b S c (fun k ↦ P < momentumNorm L k) i X
  have hW₀ (i j : Fin (n + 1)) (X : Configuration b) : 0 ≤ W i j X :=
    mul_nonneg (localTorusGridRadialPairValue_nonneg b base l I f hf₀ u i j X) (sq_nonneg _)
  have hWMeas (i j : Fin (n + 1)) : Measurable (W i j) :=
    (measurable_localTorusGridRadialPairValue b base l I f hf u i j).mul (hψ.measurable.norm.pow_const _)
  have hWB (i j : Fin (n + 1)) : ∃ D : ℝ, ∀ X, ‖W i j X‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_univ.image (hψ.norm.pow 2)).bddAbove
    have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
    have hV (X : Configuration b) : localTorusGridRadialPairValue b base l I f u i j X ≤ (u ^ 2)⁻¹ * M :=
      localTorusGridRadialPairValue_le b base l I f hM u i j X
    refine ⟨(u ^ 2)⁻¹ * M * D, fun X ↦ ?_⟩
    rw [Real.norm_of_nonneg (hW₀ i j X)]
    exact (mul_le_mul_of_nonneg_right (hV X) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hD ⟨X, mem_univ _, rfl⟩) (mul_nonneg (inv_nonneg.2 (sq_nonneg u)) hM₀))
  have h := hGrid L base I hl hu hul hRad hFit ψ high low hHigh hLow hSplit W hWMeas hWB hW₀
    (fun i j _ X hX ↦ by
      change _ ≤ (localTorusGridPairSupport b base l I i j).indicator (localTorusRadialPairValue b f u i j) X * ‖ψ X‖ ^ 2
      rw [indicator_of_mem hX]
      exact le_rfl)
  have hHighBound : (∑ i, ∫ X, torusPositionDerivativeSq b i 1 (high i) X) ≤
      (3 / κ) * G (highMomentumKinetic L P) :=
    sum_filteredHighDerivativeSq_le_occupation b P S c
  let T (m : ℕ) := ∑ i, ∫ X, torusPositionDerivativeSq b i m (low i) X
  let K (j : ℕ) := G (lowMomentumMoment L P j)
  have hLowBound (j : ℕ) : T (j + 1) ≤ (3 : ℝ) ^ (j + 1) * K j :=
    sum_filteredLowDerivativeSq_le_occupation b P S c j
  have hI (i : Fin (n + 1)) (m : ℕ) : Integrable (torusPositionDerivativeSq b i m (low i)) :=
    integrable_configurationPositionIteratedDerivative_norm_sq b i m (low i) (hLow i)
  have hJ (i : Fin (n + 1)) :
      (∫ X, torusPositionLowMoment b i l (low i) X) =
      (∫ X, torusPositionDerivativeSq b i 1 (low i) X) +
        l ^ 2 * (∫ X, torusPositionDerivativeSq b i 2 (low i) X) +
        l ^ 4 * ∫ X, torusPositionDerivativeSq b i 3 (low i) X := by
    unfold torusPositionLowMoment
    have h₂ : Integrable (fun X ↦ l ^ 2 * torusPositionDerivativeSq b i 2 (low i) X) := (hI i 2).const_mul _
    have h₃ : Integrable (fun X ↦ l ^ 4 * torusPositionDerivativeSq b i 3 (low i) X) := (hI i 3).const_mul _
    have h₁₂ : Integrable (fun X ↦ torusPositionDerivativeSq b i 1 (low i) X +
        l ^ 2 * torusPositionDerivativeSq b i 2 (low i) X) := (hI i 1).add h₂
    rw [integral_add h₁₂ h₃, integral_add (hI i 1) h₂, integral_const_mul, integral_const_mul]
  have h0 (j : ℕ) : 0 ≤ K j := finiteFourierOccupationExpectation_nonneg b S c _
    (lowMomentumMoment_nonneg L P j)
  have hLowSum : (∑ i, ∫ X, torusPositionLowMoment b i l (low i) X) ≤
      27 * (K 0 + l ^ 2 * K 1 + l ^ 4 * K 2) := by
    simp only [hJ, Finset.sum_add_distrib, ← Finset.mul_sum]
    change T 1 + l ^ 2 * T 2 + l ^ 4 * T 3 ≤ _
    have h₁ : T 1 ≤ 27 * K 0 := by
      have h := hLowBound 0
      rw [show (3 : ℝ) ^ ((0 : ℕ) + 1) = 3 by norm_num] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (h0 0))
    have h₂ : T 2 ≤ 27 * K 1 := by
      have h := hLowBound 1
      rw [show (3 : ℝ) ^ ((1 : ℕ) + 1) = 9 by norm_num] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (h0 1))
    have h₃ : T 3 ≤ 27 * K 2 := by
      simpa only [show (3 : ℝ) ^ ((2 : ℕ) + 1) = 27 by norm_num] using hLowBound 2
    calc
      _ ≤ 27 * K 0 + l ^ 2 * (27 * K 1) + l ^ 4 * (27 * K 2) :=
        add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg l)))
          (mul_le_mul_of_nonneg_left h₃ (pow_nonneg hl.le _))
      _ = _ := by ring
  exact h.trans (by
    change A * _ + B * (∑ i, ∫ X, torusPositionDerivativeSq b i 1 (high i) X) +
      (C * u / l) * (∑ i, ∫ X, torusPositionLowMoment b i l (low i) X) ≤ _
    calc
      _ ≤ A * _ + B * ((3 / κ) * G (highMomentumKinetic L P)) +
          (C * u / l) * (27 * (K 0 + l ^ 2 * K 1 + l ^ 4 * K 2)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hHighBound hB))
          (mul_le_mul_of_nonneg_left hLowSum (div_nonneg (mul_nonneg hC hu.le) hl.le))
      _ = _ := by
        change A * _ + B * ((3 / κ) * G (highMomentumKinetic L P)) +
          (C * u / l) * (27 * (K 0 + l ^ 2 * K 1 + l ^ 4 * K 2)) =
            A * _ + (B * (3 / κ)) * G (highMomentumKinetic L P) +
              (27 * C * u / l) * (K 0 + l ^ 2 * K 1 + l ^ 4 * K 2)
        ring)

end
end BoseEinstein

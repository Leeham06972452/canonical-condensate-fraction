import BoseEinstein.SharpScatteringManyBodyLower
import BoseEinstein.SharpScatteringTorusObservable
import BoseEinstein.SharpScatteringTorusSliceLower
import BoseEinstein.SharpScatteringFormClosure

/-!
# Sharp scattering in the physical many-particle forms
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical

noncomputable section

private theorem torusScatteringSlicePotential_eq_sum (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ) (hψ : Continuous ψ)
    {B : ℝ} (hψB : ∀ X, ‖ψ X‖ ≤ B) (i : Fin (n + 1)) (Y : Fin n → Torus L) :
    torusScatteringSlicePotential L v ψ i Y =
      ∑ j : Fin n, ∫ x : Torus L, v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2 := by
  obtain ⟨C, _, hC⟩ := v.periodize_bounded L
  have hWave := hψ.comp (continuous_insertNth_torus L i Y)
  unfold torusScatteringSlicePotential
  apply integral_finsetSum
  intro j _
  have hMeas : Measurable (fun x : Torus L ↦ v.periodize L (x - Y j) / 2 * ‖ψ (i.insertNth x Y)‖ ^ 2) :=
    (((v.measurable_periodize L).comp (measurable_id.sub_const (Y j))).div_const 2).mul (hWave.norm.pow 2).measurable
  apply Integrable.of_bound hMeas.aestronglyMeasurable ((C / 2) * B ^ 2)
  filter_upwards [] with x
  have hV₀ : 0 ≤ v.periodize L (x - Y j) / 2 := div_nonneg (v.periodize_nonneg L _) (by norm_num)
  have hV := div_le_div_of_nonneg_right (hC (x - Y j)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.norm_of_nonneg (mul_nonneg hV₀ (sq_nonneg _))]
  exact mul_le_mul hV (pow_le_pow_left₀ (norm_nonneg _) (hψB _) 2) (sq_nonneg _) (hV₀.trans hV)

set_option maxHeartbeats 1000000 in
/-- The moment-bound torus slice estimate, integrated over the physical
configuration measure of a finite Fourier wave. -/
theorem exists_sharpScattering_physicalFourier_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
      (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
      {μr : Measure ℝ} [IsProbabilityMeasure μr] {a l q ε : ℝ},
      0 < l → 3 * l ≤ L.val / 2 → v.range ≤ l → 0 ≤ a → ε ∈ Ioo (0 : ℝ) 1 →
      (∫ x in ball (0 : Position) l, v.value x / 2) ≤ q →
      (∀ᵐ r ∂μr, a < r ∧ r ≤ l ∧ HasNormalizedScatteringProfile v.radialValue a r) →
      (∫ x : Position, x ∂scatteringShellLaw μr) = 0 →
      let b := localTorusSliceBox L n
      let ψ := configurationFourierPolynomial b S c
      (1 - ε) ^ 2 * a * torusScatteringObservable L l μr ψ -
        sharpScatteringReplacementError ε C q v.range a l
          (3 ^ 3 * finiteFourierScatteringWeightedMoment b S c P l 0)
          (3 ^ 4 * finiteFourierScatteringWeightedMoment b S c P l 1) ≤
        (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic L P) +
          ∫ X, (Interaction.bounded v).pairEnergy b X * ‖ψ X‖ ^ 2 := by
  obtain ⟨C, hC, hFixed⟩ := exists_sharpScatteringTorusSliceLower_fourier_momentBound
  refine ⟨27 * C, by positivity, ?_⟩
  intro L n v P S c μr hProb a l q ε hl hSmall hRange ha hε hMass hSupp hCenter
  let b := localTorusSliceBox L n
  let ψ := configurationFourierPolynomial b S c
  let F (i : Fin (n + 1)) := filteredPositionFourierPolynomial b S c (fun k ↦ momentumNorm L k ≤ P) i
  let D (m : ℕ) (i : Fin (n + 1)) (Y : Fin n → Torus L) :=
    ∫ x : Torus L, torusScatteringDerivativeMoment b i m l (F i) (i.insertNth x Y)
  have hψ := continuous_configurationFourierPolynomial b S c
  obtain ⟨B, hB⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  have hB' (X : Configuration b) : ‖ψ X‖ ≤ B := hB _ (mem_image_of_mem _ (mem_univ X))
  have hA (i : Fin (n + 1)) : Integrable (torusScatteringObservableIntegrand L i l μr ψ) :=
    integrable_torusScatteringObservableIntegrand_of_bound L i l μr hψ.measurable hB'
  have hq : 0 ≤ q := (integral_nonneg fun x ↦ div_nonneg (v.nonnegative x) (by norm_num)).trans hMass
  have hInt (m : ℕ) (i : Fin (n + 1)) : Integrable (D m i) :=
    integrable_torusScatteringDerivativeMoment_slice L i m l (F i)
      (contDiff_configurationFourierPolynomial_lift b S _)
  have hG := sum_integrated_torusScatteringLowMoment_le_occupation L P l S c 0
  have hH := sum_integrated_torusScatteringLowMoment_le_occupation L P l S c 1
  refine sharpScattering_manyBody_of_slice_moments L v P S c hε (by positivity) hq ha hl
    (fun i ↦ torusScatteringObservableIntegrand L i l μr ψ) (D 1) (D 2)
    hA (hInt 1) (hInt 2) hG hH ?_
  intro i
  refine Eventually.of_forall fun Y ↦ ?_
  rw [torusScatteringSlicePotential_eq_sum L v ψ hψ hB' i Y]
  exact hFixed L i Y P S c v hl hSmall hRange ha hε hMass hSupp hCenter

end
end BoseEinstein

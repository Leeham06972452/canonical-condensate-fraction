import BoseEinstein.LocalTorusPolynomialBound
import BoseEinstein.FourierOccupationLimit
import BoseEinstein.PositionWeightedMass

/-!
# The multiple-occupation estimate on the physical kinetic form domain
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Fourier truncation extends the torus-grid estimate to every wave with
finite kinetic form energy. The position-count and interaction terms pass
through the limit as bounded observables of the sector density. -/
theorem exists_localTorusMultipleGrid_sector_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) {n : ℕ} (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ P : ℝ, 0 ≤ P →
      let b := localTorusSliceBox L n
      ∀ w : Jet b, HasFourierGradient b w →
      let G := configurationOccupationExpectation b w.1
      (u / l ^ 3) * (∑ k ∈ I, ∫ X, (localMultipleCount
        (localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ) * ‖w.1 X‖ ^ 2) ≤
      A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
        ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2) +
        B * G (highMomentumKinetic L P) + (C * u / l) * (G (lowMomentumMoment L P 0) +
          l ^ 2 * G (lowMomentumMoment L P 1) + l ^ 4 * G (lowMomentumMoment L P 2)) := by
  obtain ⟨A, B, C, hA, hB, hC, hPoly⟩ := exists_localTorusMultipleGrid_polynomial_bound f hf hf₀ hM hSupp hPos
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro L n base I l u hl hu hul hRad hFit P hP b w hw G
  let q (k : Fin 3 → ℤ) := localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  let N (v : ConfigurationL2 b) := (u / l ^ 3) * ∑ k ∈ I, ∫ X, (localMultipleCount (q k) X : ℝ) * ‖v X‖ ^ 2
  let U (v : ConfigurationL2 b) := ∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
    ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖v X‖ ^ 2
  let R (v : ConfigurationL2 b) := A * U v + B * G (highMomentumKinetic L P) + (C * u / l) *
    (G (lowMomentumMoment L P 0) + l ^ 2 * G (lowMomentumMoment L P 1) + l ^ 4 * G (lowMomentumMoment L P 2))
  let c (k : ModeAssignment (n + 1)) := (configurationFourierBasis b).repr w.1 k
  have hN : Continuous N := continuous_const.mul (continuous_finsetSum _ (fun k _ ↦
    continuous_integral_localMultipleCount ((measurePreserving_localTorusPositionLift L).measurable
      (measurableSet_localHalfOpenCube (localGridOrigin base l k) l))))
  have hU : Continuous U := by
    refine continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))
    exact continuous_integral_weighted_norm_sq _ (measurable_localTorusGridRadialPairValue b base l I f hf u i j)
      (localTorusGridRadialPairValue_nonneg b base l I f hf₀ u i j) (localTorusGridRadialPairValue_le b base l I f hM u i j)
  have hR : Continuous R := ((continuous_const.mul hU).add continuous_const).add continuous_const
  refine configurationFourier_limit_le b w.1 N R hN hR (fun S ↦ ?_)
  let v : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
  let ψ := configurationFourierPolynomial b S c
  let H := finiteFourierOccupationExpectation b S c
  have hAE : (v : Configuration b → ℂ) =ᵐ[volume] ψ :=
    configurationFourierPolynomial_sum_ae b S c
  have hWeight (g : Configuration b → ℝ) :
      (∫ X, g X * ‖ψ X‖ ^ 2) = ∫ X, g X * ‖v X‖ ^ 2 :=
    integral_congr_ae (hAE.symm.mono (fun X hx ↦ by
      change g X * ‖ψ X‖ ^ 2 = g X * ‖v X‖ ^ 2
      rw [hx]))
  have hHigh : H (highMomentumKinetic L P) ≤ G (highMomentumKinetic L P) := by
    refine finiteFourierOccupationExpectation_le_full b w.1 _ ?_
      (configurationOccupationExpectation_high_summable b w hw P) S
    intro k
    unfold highMomentumKinetic
    split
    · exact mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)
    · exact le_rfl
  have hLow (j : ℕ) : H (lowMomentumMoment L P j) ≤ G (lowMomentumMoment L P j) :=
    finiteFourierOccupationExpectation_le_full b w.1 _ (lowMomentumMoment_nonneg L P j)
      (configurationOccupationExpectation_low_summable b w hw hP j) S
  have h := hPoly L base I hl hu hul hRad hFit P S c
  change (u / l ^ 3) * (∑ k ∈ I, ∫ X : Configuration b, (localMultipleCount (q k) X : ℝ) * ‖ψ X‖ ^ 2) ≤
    A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
      ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖ψ X‖ ^ 2) +
    B * H (highMomentumKinetic L P) + (C * u / l) * (H (lowMomentumMoment L P 0) +
      l ^ 2 * H (lowMomentumMoment L P 1) + l ^ 4 * H (lowMomentumMoment L P 2)) at h
  simp_rw [hWeight] at h
  change N v ≤ R v
  refine h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hHigh hB)) ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hLow 0) (mul_le_mul_of_nonneg_left (hLow 1) (sq_nonneg l)))
      (mul_le_mul_of_nonneg_left (hLow 2) (pow_nonneg hl.le _)))
    (div_nonneg (mul_nonneg hC hu.le) hl.le)

end
end BoseEinstein

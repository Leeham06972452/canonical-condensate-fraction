import BoseEinstein.LocalTorusSpectralBound

/-!
# Multiple-occupation estimates in terms of the massive ideal entropy defect
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

set_option maxHeartbeats 1800000 in
/-- At the logarithmic momentum cutoff, the local count is controlled by
the physical local pair expectation, the massive reference defect, and
the finite-volume ideal pressure and moment bounds. -/
theorem exists_localTorusMultipleGrid_fockSpectral_defect_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ A B C D D₀ D₁ D₂ u₀ : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < D ∧ 0 < D₀ ∧ 0 < D₁ ∧ 0 < D₂ ∧ 0 < u₀ ∧
      ∀ (L : SideLength) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u β m : ℝ},
      1 ≤ L.val → 0 < l → 0 < u → u ≤ u₀ → u ≤ l → u * R₀ ≤ l / 2 → β₀ ≤ β → 0 < m →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : FockSpectralTrial L v, Summable s.weightedSectorEnergy →
      let P := -Real.log u
      let R := s.massiveReferenceDefect β m
      (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤
        A * s.localGridPairEnergyMean base l I + B * (R + D * u ^ 2 * L.val ^ 3) +
        (C * u / l) * ((D₀ + l ^ 2 * D₁ + l ^ 4 * D₂) * L.val ^ 3 +
          ((lowMomentumTiltCoefficient P 0)⁻¹ + l ^ 2 * (lowMomentumTiltCoefficient P 1)⁻¹ +
            l ^ 4 * (lowMomentumTiltCoefficient P 2)⁻¹) * R) := by
  obtain ⟨A, B, C, hA, hB, hC, hGrid⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_bound f hf hf₀ hM hSupp hPos
  obtain ⟨D, hD, u₀, hu₀, hK⟩ := exists_fock_highMomentumKinetic_le_defect
    (ε := 1 / 2) hβ₀ (by norm_num) (by norm_num)
  obtain ⟨D₀, hD₀, hLow₀⟩ := exists_fock_lowMomentumMoment_le_defect hβ₀ 0
  obtain ⟨D₁, hD₁, hLow₁⟩ := exists_fock_lowMomentumMoment_le_defect hβ₀ 1
  obtain ⟨D₂, hD₂, hLow₂⟩ := exists_fock_lowMomentumMoment_le_defect hβ₀ 2
  refine ⟨A, 2 * B, C, D, D₀, D₁, D₂, min u₀ 1, hA, mul_nonneg (by norm_num) hB, hC, hD, hD₀, hD₁, hD₂,
    lt_min hu₀ zero_lt_one, fun L base I l u β m hL hl hu hu' hul hRad hβ hm hFit v hProfile s hE ↦ ?_⟩
  dsimp only
  let P := -Real.log u
  let R := s.massiveReferenceDefect β m
  have hP : 0 ≤ P := neg_nonneg.mpr (Real.log_nonpos hu.le (hu'.trans (min_le_right _ _)))
  have hH := hK L v s hL hu (hu'.trans (min_le_left _ _)) hβ hm hE
  have hH' : s.modeExpectation (highMomentumKinetic L P) ≤ 2 * (R + D * u ^ 2 * L.val ^ 3) := by
    change (1 - 1 / 2) * s.modeExpectation (highMomentumKinetic L P) ≤ R + D * u ^ 2 * L.val ^ 3 at hH
    linarith only [hH]
  have hLow := add_le_add
    (add_le_add (hLow₀ L v s hL hβ hm hP hE)
      (mul_le_mul_of_nonneg_left (hLow₁ L v s hL hβ hm hP hE) (sq_nonneg l)))
    (mul_le_mul_of_nonneg_left (hLow₂ L v s hL hβ hm hP hE) (pow_nonneg hl.le 4))
  refine (hGrid L base I hl hu hul hRad hFit P hP v hProfile s hE).trans ?_
  refine (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH' hB))
    (mul_le_mul_of_nonneg_left hLow (div_nonneg (mul_nonneg hC hu.le) hl.le))).trans_eq ?_
  change A * s.localGridPairEnergyMean base l I + B * (2 * (R + D * u ^ 2 * L.val ^ 3)) +
    (C * u / l) * ((D₀ * L.val ^ 3 + (lowMomentumTiltCoefficient P 0)⁻¹ * R) +
      l ^ 2 * (D₁ * L.val ^ 3 + (lowMomentumTiltCoefficient P 1)⁻¹ * R) +
      l ^ 4 * (D₂ * L.val ^ 3 + (lowMomentumTiltCoefficient P 2)⁻¹ * R)) = _
  ring

end
end BoseEinstein

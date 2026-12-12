import BoseEinstein.LocalCellSmoothBound

/-!
# Multiple occupation for smooth many-particle waves on a Euclidean grid
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ContDiff

noncomputable section

set_option maxHeartbeats 1450000 in
/-- The multiple-occupation bound on a grid of smooth Euclidean slices.
Its constants are independent of the cell size, interaction scale and number of labels. -/
theorem exists_localSmoothMultipleGrid_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ {n : ℕ} (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      ∀ (ψ : LocalConfiguration n → ℂ) (high low : Fin (n + 1) → LocalConfiguration n → ℂ),
      (∀ i, ContDiff ℝ ∞ (high i)) → (∀ i, ContDiff ℝ ∞ (low i)) →
      (∀ i z, ψ z = high i z + low i z) →
      Integrable (fun z ↦ ‖ψ z‖ ^ 2) →
      (∀ i, Integrable (localConfigurationDerivativeSq 1 i (high i))) →
      (∀ i, Integrable (localConfigurationLowMoment l i (low i))) →
      (u / l ^ 3) * (∑ k ∈ I, ∫ z,
        (localMultipleCount (localHalfOpenCube (localGridOrigin base l k) l) z : ℝ) * ‖ψ z‖ ^ 2) ≤
        A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
          ∫ z, localConfigurationPairWeight f u ψ i j z) +
        B * (∑ i, ∫ z, localConfigurationDerivativeSq 1 i (high i) z) +
        (C * u / l) * (∑ i, ∫ z, localConfigurationLowMoment l i (low i) z) := by
  obtain ⟨A, B, C, hA, hB, hC, hCell⟩ := exists_localSmoothMultipleCell_bound f hf hf₀ hM hSupp hPos
  refine ⟨A, B, 343 * C, hA, hB, mul_nonneg (by norm_num) hC, ?_⟩
  intro n base I l u hl hu hul hRad ψ high low hHigh hLow hSplit hMass hKin hMom
  let Q (k : Fin 3 → ℤ) := localHalfOpenCube (localGridOrigin base l k) l
  let enlarged (k : Fin 3 → ℤ) := localGridEnlargedCube (localGridOrigin base l k) l
  let W := localConfigurationPairWeight f u ψ
  let D (i : Fin (n + 1)) := localConfigurationDerivativeSq 1 i (high i)
  let F (i : Fin (n + 1)) := localConfigurationLowMoment l i (low i)
  let U (k : Fin 3 → ℤ) := ∑ i, ∫ z, if z i ∈ Q k then
    (selectedCellPartner (localCellLabels (Q k) z) i).elim 0 (fun j ↦ W i j z) else 0
  let K (k : Fin 3 → ℤ) := ∑ i, ∫ z, if z i ∈ Q k then D i z else 0
  let G (k : Fin 3 → ℤ) := ∑ i, ∫ z, if z i ∈ enlarged k then F i z else 0
  let N (k : Fin 3 → ℤ) := ∫ z, (localMultipleCount (Q k) z : ℝ) * ‖ψ z‖ ^ 2
  have hPair : (∑ k ∈ I, U k) ≤ ∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, ∫ z, W i j z :=
    sum_localCellPartnerIntegrals_le I Q (fun _ ↦ measurableSet_localHalfOpenCube _ _)
      (pairwise_disjoint_localGridCells base hl) W
      (integrable_localConfigurationPairWeight f hf hM u ψ hMass)
      (localConfigurationPairWeight_nonneg f hf₀ u ψ)
  have hK : (∑ k ∈ I, K k) ≤ ∑ i, ∫ z, D i z := by
    dsimp only [K]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ ↦ sum_localGridKinetic_integrals_le base hl I (fun z ↦ z i)
      (measurable_pi_apply i) (D i) (hKin i) (fun _ ↦ sq_nonneg _))
  have hG : (∑ k ∈ I, G k) ≤ 343 * ∑ i, ∫ z, F i z := by
    dsimp only [G]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ sum_localGridEnlarged_integrals_le base hl I (fun z ↦ z i)
      (measurable_pi_apply i) (F i) (hMom i) (localConfigurationLowMoment_nonneg l i (low i)))
  have hOne (k : Fin 3 → ℤ) : (u / l ^ 3) * N k ≤ A * U k + B * K k + (C * u / l) * G k :=
    hCell (localGridOrigin base l k) hl hu hul hRad ψ high low hHigh hLow hSplit hMass hKin hMom
  have hSum := Finset.sum_le_sum (s := I) (fun k _ ↦ hOne k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  apply hSum.trans
  calc
    _ ≤ A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, ∫ z, W i j z) +
        B * (∑ i, ∫ z, D i z) + (C * u / l) * (343 * ∑ i, ∫ z, F i z) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPair hA) (mul_le_mul_of_nonneg_left hK hB))
        (mul_le_mul_of_nonneg_left hG (div_nonneg (mul_nonneg hC hu.le) hl.le))
    _ = _ := by
      change A * _ + B * _ + (C * u / l) * (343 * (∑ i, ∫ z, F i z)) =
        A * _ + B * _ + (343 * C * u / l) * (∑ i, ∫ z, F i z)
      ring

end
end BoseEinstein

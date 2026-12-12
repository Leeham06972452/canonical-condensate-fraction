import BoseEinstein.VacancyGridCounts

/-!
# Inserting a confined singleton bounds neighboring partition functions
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 550000 in
/-- The vacancy expectation multiplied by the confined weight is bounded
by the available particle labels and the neighboring partition ratio. -/
theorem hardSphere_vacancyGrid_le_partitionRatio {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ i j : I, i ≠ j → 2 * (a.val / 4) ≤ torusDistance b.side (z i) (z j))
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let t := T.val⁻¹ / 2
    let W := freeSingletonLoopMeasure b t (confinedSingletonEvent b t (a.val / 4) 0)
    W * (∫⁻ p, vacantSiteCount A t (2 * a.val) z p ∂canonicalLoopMeasure A (.hardSphere a) T) ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
        (interactionPartitionFunction B (.hardSphere a) T / interactionPartitionFunction A (.hardSphere a) T) := by
  intro A B t W
  let μ := canonicalLoopMeasure A (.hardSphere a) T
  let ν := canonicalLoopMeasure B (.hardSphere a) T
  let Z₁ := ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)
  let Z₂ := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let N := ((m + 1 : ℕ) : ℝ≥0∞)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure B (.hardSphere a) T hZ₂
  have hCount : (∫⁻ p, occupiedVacancyCount b a t m z p ∂ν) ≤ N := by
    calc
      _ ≤ ∫⁻ _p, N ∂ν := lintegral_mono fun p ↦ occupiedVacancyCount_le_particles b a t m z hSep p
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hMass := hardSphere_vacancyGrid_mass_identity b a T m z hZ₁ hZ₂
  change Z₂ * (∫⁻ p, occupiedVacancyCount b a t m z p ∂ν) =
    Z₁ * (W * ∫⁻ p, vacantSiteCount A t (2 * a.val) z p ∂μ) at hMass
  have hProd : Z₁ * (W * ∫⁻ p, vacantSiteCount A t (2 * a.val) z p ∂μ) ≤ Z₂ * N :=
    hMass.symm.trans_le (mul_le_mul_of_nonneg_left hCount zero_le)
  have hPos : Z₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hZ₁).ne'
  have hFin : Z₁ ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ ≤ (Z₂ * N) / Z₁ :=
      (ENNReal.le_div_iff_mul_le (Or.inl hPos) (Or.inl hFin)).mpr
        (by simpa only [mul_comm Z₁] using hProd)
    _ = N * (Z₂ / Z₁) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [ENNReal.ofReal_div_of_pos hZ₁]

set_option maxHeartbeats 550000 in
/-- An extensive mean vacancy count and a uniformly positive confined
singleton weight give a uniform real lower partition-ratio bound. -/
theorem hardSphere_adjacent_partitionRatio_ge_of_vacancyMean {I : Type*} [Fintype I]
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (m : ℕ) (z : I → Torus b.side)
    (hSep : ∀ i j : I, i ≠ j → 2 * (a.val / 4) ≤ torusDistance b.side (z i) (z j))
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {D ω η : ℝ} (hD : 0 < D) (hω : 0 ≤ ω)
    (hd : ((m + 1 : ℕ) : ℝ) ≤ D * b.volume)
    (hW : ENNReal.ofReal ω ≤ freeSingletonLoopMeasure b (T.val⁻¹ / 2)
      (confinedSingletonEvent b (T.val⁻¹ / 2) (a.val / 4) 0))
    (hVac : ENNReal.ofReal (η * b.volume) ≤
      ∫⁻ p, vacantSiteCount (b.withParticles m) (T.val⁻¹ / 2) (2 * a.val) z p
        ∂canonicalLoopMeasure (b.withParticles m) (.hardSphere a) T) :
    ω * η / D ≤ interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T /
      interactionPartitionFunction (b.withParticles m) (.hardSphere a) T := by
  let R := interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T /
    interactionPartitionFunction (b.withParticles m) (.hardSphere a) T
  have hR : 0 ≤ R := div_nonneg hZ₂.le hZ₁.le
  have hBound : ENNReal.ofReal (ω * η * b.volume) ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * R) := by
    rw [mul_assoc ω, ENNReal.ofReal_mul hω, ENNReal.ofReal_mul (Nat.cast_nonneg (m + 1)),
      ENNReal.ofReal_natCast]
    exact (mul_le_mul hW hVac zero_le zero_le).trans
      (hardSphere_vacancyGrid_le_partitionRatio b a T m z hSep hZ₁ hZ₂)
  have hReal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg (m + 1)) hR)).mp hBound
  apply (div_le_iff₀ hD).mpr
  apply (mul_le_mul_iff_of_pos_right b.volume_pos).mp
  exact hReal.trans ((mul_le_mul_of_nonneg_right hd hR).trans_eq (mul_right_comm D b.volume R |>.trans
    (by rw [mul_comm D R])))

end
end BoseEinstein

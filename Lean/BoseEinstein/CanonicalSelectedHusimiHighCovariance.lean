import BoseEinstein.CanonicalSelectedHusimiCovariance

/-!
# Physical high-frequency Husimi covariance bounds
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ENNReal ComplexConjugate

noncomputable section

open private occupation_count_le_total from BoseEinstein.CanonicalSelectedHusimi

variable {b : Box} {v : Interaction}

private theorem SectorSpectralTrial.modeProbability_mul_count_summable
    (s : SectorSpectralTrial b v) (k : Mode) :
    Summable (fun a : Occupation b.particles ↦ s.modeProbability a * (a.counts k : ℝ)) := by
  refine (s.modeProbability_hasSum.summable.mul_right (b.particles : ℝ)).of_nonneg_of_le
    (fun a ↦ mul_nonneg (s.modeProbability_nonneg a) (Nat.cast_nonneg _)) (fun a ↦ ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast occupation_count_le_total a k) (s.modeProbability_nonneg a)

/-- The actual oscillator variance consists of the mode occupation and
one vacuum unit from the coherent measurement. -/
theorem SectorSpectralTrial.integral_selectedHusimi_coordinate_norm_sq
    (s : SectorSpectralTrial b v) (S : Finset Mode) (j : S) :
    (∫ z, ‖z j‖ ^ 2 ∂s.selectedHusimiMeasure S) =
      1 + ∑' a : Occupation b.particles, s.modeProbability a * (a.counts j : ℝ) := by
  have h₀ (a : Occupation b.particles) : 0 ≤ s.modeProbability a * (a.counts j : ℝ) :=
    mul_nonneg (s.modeProbability_nonneg a) (Nat.cast_nonneg _)
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ ↦ sq_nonneg _))
    (add_nonneg zero_le_one (tsum_nonneg h₀))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (s.integrable_selectedHusimi_coordinate_norm_sq S j)
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)), s.lintegral_selectedHusimi_coordinate_norm_sq S j,
    ENNReal.ofReal_add zero_le_one (tsum_nonneg h₀), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg h₀ (s.modeProbability_mul_count_summable j)]
  rw [add_comm]
  apply congrArg ((1 : ℝ≥0∞) + ·)
  exact tsum_congr (fun a : Occupation b.particles ↦ by
    rw [ENNReal.ofReal_mul (s.modeProbability_nonneg a), ENNReal.ofReal_natCast])

private theorem occupation_highWeightedCount_le (L : SideLength) {N : ℕ} (n : Occupation N)
    (S : Finset Mode) (c : S → ℂ) {P M : ℝ} (hP : 0 < P)
    (hc : ∀ j, ‖c j‖ ≤ M) (hz : ∀ j : S, momentumNorm L j ≤ P → c j = 0) :
    (∑ j, ‖c j‖ ^ 2 * (n.counts j : ℝ)) ≤ (M / P) ^ 2 * occupationKineticEnergy L n := by
  classical
  have ht (j : S) : ‖c j‖ ^ 2 * (n.counts j : ℝ) ≤
      (M / P) ^ 2 * ((n.counts j : ℝ) * momentumNorm L j ^ 2) := by
    by_cases hj : momentumNorm L j ≤ P
    · rw [hz j hj, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      positivity
    · have hM : 0 ≤ M := (norm_nonneg (c j)).trans (hc j)
      have hcoef : ‖c j‖ ≤ (M / P) * momentumNorm L j := by
        have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hj) (div_nonneg hM hP.le)
        rw [div_mul_cancel₀ _ hP.ne'] at hm
        exact (hc j).trans hm
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcoef 2)
        (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow]; ring)
  refine (Finset.sum_le_sum (fun j _ ↦ ht j)).trans ?_
  rw [← Finset.mul_sum, occupationKineticEnergy_eq_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.sum_coe_sort S (fun j ↦ (n.counts j : ℝ) * momentumNorm L j ^ 2)]
  have hzero (j : Mode) (_ : j ∈ S) (hj : j ∉ S ∩ n.counts.support) :
      (n.counts j : ℝ) * momentumNorm L j ^ 2 = 0 := by
    rw [Finsupp.notMem_support_iff.mp (fun hs ↦ hj (Finset.mem_inter.mpr ⟨‹j ∈ S›, hs⟩)),
      Nat.cast_zero, zero_mul]
  rw [← Finset.sum_subset Finset.inter_subset_left hzero]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ by positivity)

/-- The variance of a high-frequency probe contains its vacuum norm and
an occupation term controlled by the actual physical kinetic energy.
The estimate is uniform in the cardinality of the measured set. -/
theorem SectorSpectralTrial.integral_selectedHusimi_linear_norm_sq_high_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (S : Finset Mode) (c : S → ℂ) {P M : ℝ} (hP : 0 < P)
    (hc : ∀ j, ‖c j‖ ≤ M) (hz : ∀ j : S, momentumNorm b.side j ≤ P → c j = 0) :
    (∫ z, ‖∑ j, conj (z j) * c j‖ ^ 2 ∂s.selectedHusimiMeasure S) ≤
      (∑ j, ‖c j‖ ^ 2) + (M / P) ^ 2 * s.energy := by
  let F (j : S) (a : Occupation b.particles) :=
    ‖c j‖ ^ 2 * (s.modeProbability a * (a.counts j : ℝ))
  have hF (j : S) : Summable (F j) := (s.modeProbability_mul_count_summable j).mul_left _
  have hG : Summable (fun a : Occupation b.particles ↦ ∑ j, F j a) := summable_sum (fun j _ ↦ hF j)
  have hK := (s.modeMeanKinetic_le_energy.1).mul_right ((M / P) ^ 2)
  rw [s.integral_selectedHusimi_linear_norm_sq hs]
  simp_rw [s.integral_selectedHusimi_coordinate_norm_sq, mul_add, mul_one, ← tsum_mul_left]
  rw [Finset.sum_add_distrib]
  apply add_le_add_right
  change (∑ j, ∑' a, F j a) ≤ _
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hF j)]
  calc
    _ ≤ ∑' a : Occupation b.particles,
        s.modeProbability a * occupationKineticEnergy b.side a * (M / P) ^ 2 := by
      refine hG.tsum_le_tsum (fun a ↦ ?_) hK
      have he : (∑ j, F j a) =
          s.modeProbability a * ∑ j, ‖c j‖ ^ 2 * (a.counts j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ ↦ by dsimp only [F]; ring)
      rw [he]
      exact (mul_le_mul_of_nonneg_left (occupation_highWeightedCount_le b.side a S c hP hc hz)
        (s.modeProbability_nonneg a)).trans_eq (by ring)
    _ ≤ _ := by
      rw [tsum_mul_right, mul_comm]
      exact mul_le_mul_of_nonneg_left s.modeMeanKinetic_le_energy.2 (sq_nonneg _)

end
end BoseEinstein

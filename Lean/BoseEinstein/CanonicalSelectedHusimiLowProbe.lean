import BoseEinstein.CanonicalSelectedHusimiCovariance
import BoseEinstein.CanonicalSelectedHusimiSplit
import BoseEinstein.LocalStateWeylThermalReference

/-!
# Uniform low momentum replacement in the canonical Husimi measurement
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

variable {b : Box} {v : Interaction}

/-- A subset of the simultaneous measurement uses at most the fixed particle
budget, with one unit of Husimi noise per measured coordinate. -/
theorem SectorSpectralTrial.sum_integral_selectedHusimi_coordinate_norm_sq_le
    (s : SectorSpectralTrial b v) (A : Finset Mode) (D : Finset A) :
    (∑ j ∈ D, ∫ z, ‖z j‖ ^ 2 ∂s.selectedHusimiMeasure A) ≤
      (b.particles : ℝ) + D.card := by
  classical
  let e : A ↪ Mode := ⟨Subtype.val, Subtype.val_injective⟩
  have hCount (n : Occupation b.particles) :
      (∑ j ∈ D, n.counts (j : Mode)) ≤ b.particles := by
    change (∑ j ∈ D, n.counts (e j)) ≤ b.particles
    rw [← Finset.sum_map D e (fun j ↦ n.counts j)]
    let B := D.map e
    have hzero (j : Mode) (_ : j ∈ B) (hj : j ∉ B ∩ n.counts.support) :
        n.counts j = 0 := Finsupp.notMem_support_iff.mp
          (fun hn ↦ hj (Finset.mem_inter.mpr ⟨‹j ∈ B›, hn⟩))
    rw [← Finset.sum_subset Finset.inter_subset_left hzero]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ ↦ Nat.zero_le _)).trans_eq n.total
  have hSum (F : A → Occupation b.particles → ℝ≥0∞) (E : Finset A) :
      (∑ j ∈ E, ∑' n, F j n) = ∑' n, ∑ j ∈ E, F j n := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert j E hj ih =>
      simp only [Finset.sum_insert hj, ih, ENNReal.tsum_add]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (s.integrable_selectedHusimi_coordinate_norm_sq A _)
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)),
    s.lintegral_selectedHusimi_coordinate_norm_sq A]
  rw [Finset.sum_add_distrib, hSum, Finset.sum_const, nsmul_one]
  refine add_le_add_left ?_ _
  calc
    _ = ∑' n : Occupation b.particles,
        ENNReal.ofReal (s.modeProbability n) * ∑ j ∈ D, (n.counts (j : Mode) : ℝ≥0∞) := by
      apply tsum_congr
      intro n
      rw [Finset.mul_sum]
    _ ≤ ∑' n : Occupation b.particles, ENNReal.ofReal (s.modeProbability n) *
        (b.particles : ℝ≥0∞) := ENNReal.tsum_le_tsum (fun n ↦
          mul_le_mul_right (by exact_mod_cast hCount n) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg s.modeProbability_nonneg
        s.modeProbability_hasSum.summable, s.modeProbability_hasSum.tsum_eq,
        ENNReal.ofReal_one, one_mul]

/-- The coefficient error on a chosen subset of the joint canonical
measurement costs its cardinality and the total particle count. -/
theorem SectorSpectralTrial.integral_selectedHusimi_linear_norm_sq_le
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (A : Finset Mode) (D : Finset A) (c : A → ℂ) {M : ℝ}
    (hc : ∀ j ∈ D, ‖c j‖ ≤ M) (hz : ∀ j ∉ D, c j = 0) :
    (∫ z, ‖∑ j, conj (z j) * c j‖ ^ 2 ∂s.selectedHusimiMeasure A) ≤
      M ^ 2 * ((b.particles : ℝ) + D.card) := by
  classical
  rw [s.integral_selectedHusimi_linear_norm_sq hs]
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun j _ hj ↦ by simp [hz j hj])]
  calc
    _ ≤ ∑ j ∈ D, M ^ 2 * ∫ z, ‖z j‖ ^ 2 ∂s.selectedHusimiMeasure A :=
      Finset.sum_le_sum (fun j hj ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc j hj) 2)
        (integral_nonneg (fun _ ↦ sq_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (s.sum_integral_selectedHusimi_coordinate_norm_sq_le A D) (sq_nonneg _)

end
end BoseEinstein




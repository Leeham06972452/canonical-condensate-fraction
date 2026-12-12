import BoseEinstein.CanonicalSelectedHusimi
import BoseEinstein.FiniteModeHusimiMoments

/-!
# Diagonal second moments of the actual joint canonical Husimi law
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private selectedModeCounts_val_injective occupation_count_le_total from BoseEinstein.CanonicalSelectedHusimi

private theorem lintegral_selectedHusimiVectorDensity_coordinate (b : Box) (S : Finset Mode)
    (ψ : BosonicL2 b) (j : S) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2) * selectedHusimiVectorDensity b S ψ z) =
      ∑' n : Occupation b.particles, ENNReal.ofReal (‖(occupationBasis b).repr ψ n‖ ^ 2) *
        ((n.counts j : ℝ≥0∞) + 1) := by
  let C (q : (Mode →₀ ℕ) × SelectedModeCounts b.particles S) :=
    ENNReal.ofReal (((q.2 j : ℕ) + 1 : ℝ) * ‖⟪selectedOccupationVector b S q, ψ⟫_ℂ‖ ^ 2)
  have hSubset : Function.support C ⊆ range (selectedOccupationIndex S) := by
    intro q hq
    by_contra hn
    change C q ≠ 0 at hq
    exact hq (by simp [C, selectedOccupationVector_of_not_range b S q hn])
  have hFrame (e : Mode →₀ ℕ) :
      (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2) * ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)) =
        ∑' a, C (e, a) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _), selectedHusimiAnalyzer_overlap]
    rw [lintegral_finiteHusimiAmplitude_coordinate_norm_sq _ selectedModeCounts_val_injective, tsum_fintype]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  have hm (e : Mode →₀ ℕ) : Measurable (fun z : S → ℂ ↦ ENNReal.ofReal (‖z j‖ ^ 2) *
      ENNReal.ofReal (‖⟪selectedHusimiAnalyzer b S e z, ψ⟫_ℂ‖ ^ 2)) := by
    simp_rw [selectedHusimiAnalyzer_overlap]
    exact ((continuous_apply j).norm.pow 2).measurable.ennreal_ofReal.mul
      ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
  simp_rw [selectedHusimiVectorDensity, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (fun e ↦ (hm e).aemeasurable)]
  simp_rw [hFrame]
  rw [← ENNReal.tsum_prod', ← (selectedOccupationIndex_injective S).tsum_eq hSubset]
  apply tsum_congr
  intro n
  dsimp only [C]
  rw [selectedOccupationVector_index, HilbertBasis.repr_apply_apply]
  change ENNReal.ofReal (((n.counts j : ℕ) + 1 : ℝ) * ‖⟪occupationBasis b n, ψ⟫_ℂ‖ ^ 2) = _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, mul_comm]

variable {b : Box} {v : Interaction}

private theorem sectorModeProbability_eq_sum_support (s : SectorSpectralTrial b v) (n : Occupation b.particles) :
    (∑' i : Function.support s.weight, ENNReal.ofReal (s.weight i) *
      ENNReal.ofReal (‖(occupationBasis b).repr (formEmbedding b v (s.state i)) n‖ ^ 2)) =
      ENNReal.ofReal (s.modeProbability n) := by
  let A (i : s.Index) := ‖(occupationBasis b).repr (formEmbedding b v (s.state i)) n‖ ^ 2
  have hA (i : s.Index) : A i ≤ 1 := by
    change ‖(occupationBasis b).repr (formEmbedding b v (s.state i)) n‖ ^ 2 ≤ 1
    rw [HilbertBasis.repr_apply_apply]
    have hw : ‖formEmbedding b v (s.state i)‖ = 1 := s.orthonormal_state.norm_eq_one i
    have hb := (occupationBasis b).orthonormal.norm_eq_one n
    exact (pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [hb, hw, one_mul] using norm_inner_le_norm (𝕜 := ℂ)
        (occupationBasis b n) (formEmbedding b v (s.state i))) 2).trans_eq (one_pow _)
  have hnon (i : s.Index) : 0 ≤ s.weight i * A i := mul_nonneg (s.weight_nonneg i) (sq_nonneg _)
  have hS := s.weight_sum.summable.of_nonneg_of_le hnon
    (fun i ↦ mul_le_of_le_one_right (s.weight_nonneg i) (hA i))
  change (∑' i : Function.support s.weight, ENNReal.ofReal (s.weight i) * ENNReal.ofReal (A i)) =
    ENNReal.ofReal (s.modeProbability n)
  have hSubset : Function.support (fun i ↦ ENNReal.ofReal (s.weight i) * ENNReal.ofReal (A i)) ⊆
      range (Subtype.val : Function.support s.weight → s.Index) := by
    intro i hi
    by_contra hn
    have hz : s.weight i = 0 := by
      by_contra hw
      exact hn ⟨⟨i, hw⟩, rfl⟩
    exact hi (by simp [hz])
  rw [Subtype.val_injective.tsum_eq hSubset]
  change _ = ENNReal.ofReal (∑' i : s.Index, s.weight i * A i)
  rw [ENNReal.ofReal_tsum_of_nonneg hnon hS]
  exact tsum_congr (fun i ↦ (ENNReal.ofReal_mul (s.weight_nonneg i)).symm)

/-- Every coordinate of the actual simultaneous canonical Husimi law
has variance equal to its physical mean occupation plus one. -/
theorem SectorSpectralTrial.lintegral_selectedHusimi_coordinate_norm_sq (s : SectorSpectralTrial b v)
    (S : Finset Mode) (j : S) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2) ∂s.selectedHusimiMeasure S) =
      (∑' n : Occupation b.particles, ENNReal.ofReal (s.modeProbability n) * (n.counts j : ℝ≥0∞)) + 1 := by
  let I := Function.support s.weight
  let : Countable I := s.weight_sum.summable.countable_support.to_subtype
  let N (z : S → ℂ) := ENNReal.ofReal (‖z j‖ ^ 2)
  let D (i : I) := selectedHusimiVectorDensity b S (formEmbedding b v (s.state i))
  let w (i : I) := ENNReal.ofReal (s.weight i)
  let f (i : I) (n : Occupation b.particles) :=
    ENNReal.ofReal (‖(occupationBasis b).repr (formEmbedding b v (s.state i)) n‖ ^ 2)
  have hm : Measurable N := ((continuous_apply j).norm.pow 2).measurable.ennreal_ofReal
  have hD (i : I) : Measurable (D i) := measurable_selectedHusimiVectorDensity b S _
  change (∫⁻ z, N z ∂s.selectedHusimiMeasure S) = _
  rw [SectorSpectralTrial.selectedHusimiMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (s.measurable_selectedHusimiDensity S) hm]
  have hF (z : S → ℂ) : (s.selectedHusimiDensity S * N) z = ∑' i : I, w i * (N z * D i z) := by
    change s.selectedHusimiDensity S z * N z = _
    rw [s.selectedHusimiDensity_eq_support, ← ENNReal.tsum_mul_right]
    exact tsum_congr (fun i ↦ by
      change w i * D i z * N z = w i * (N z * D i z)
      rw [mul_assoc, mul_comm (D i z)])
  simp_rw [hF]
  rw [lintegral_tsum (f := fun i z ↦ w i * (N z * D i z))
    (fun i ↦ (measurable_const.mul (hm.mul (hD i))).aemeasurable)]
  have hRow (i : I) : (∫⁻ z, w i * (N z * D i z)) =
      ∑' n : Occupation b.particles, (w i * f i n) * ((n.counts j : ℝ≥0∞) + 1) := by
    rw [lintegral_const_mul'' (w i) (f := fun z ↦ N z * D i z) (hm.mul (hD i)).aemeasurable]
    change w i * (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2) *
      selectedHusimiVectorDensity b S (formEmbedding b v (s.state i)) z) = _
    rw [lintegral_selectedHusimiVectorDensity_coordinate, ← ENNReal.tsum_mul_left]
    exact tsum_congr (fun n ↦ by
      change w i * (f i n * ((n.counts j : ℝ≥0∞) + 1)) = _
      rw [mul_assoc])
  simp_rw [hRow]
  rw [ENNReal.tsum_comm]
  have hCol (n : Occupation b.particles) :
      (∑' i : I, (w i * f i n) * ((n.counts j : ℝ≥0∞) + 1)) =
        ENNReal.ofReal (s.modeProbability n) * ((n.counts j : ℝ≥0∞) + 1) := by
    rw [ENNReal.tsum_mul_right]
    exact congrArg (· * ((n.counts j : ℝ≥0∞) + 1)) (sectorModeProbability_eq_sum_support s n)
  simp_rw [hCol, mul_add, mul_one]
  rw [ENNReal.tsum_add]
  rw [← ENNReal.ofReal_tsum_of_nonneg s.modeProbability_nonneg s.modeProbability_hasSum.summable,
    s.modeProbability_hasSum.tsum_eq, ENNReal.ofReal_one]

/-- In a fixed canonical sector the joint outcome coordinate is square
integrable. -/
theorem SectorSpectralTrial.lintegral_selectedHusimi_coordinate_norm_sq_le (s : SectorSpectralTrial b v)
    (S : Finset Mode) (j : S) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2) ∂s.selectedHusimiMeasure S) ≤ (b.particles : ℝ≥0∞) + 1 := by
  rw [s.lintegral_selectedHusimi_coordinate_norm_sq]
  apply add_le_add_left
  calc
    _ ≤ ∑' n : Occupation b.particles, ENNReal.ofReal (s.modeProbability n) * (b.particles : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum (fun n ↦ mul_le_mul_right (by exact_mod_cast occupation_count_le_total n j) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg s.modeProbability_nonneg
        s.modeProbability_hasSum.summable, s.modeProbability_hasSum.tsum_eq, ENNReal.ofReal_one, one_mul]

end
end BoseEinstein

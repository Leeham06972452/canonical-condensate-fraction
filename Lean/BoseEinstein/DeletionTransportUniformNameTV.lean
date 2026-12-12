import BoseEinstein.DeletionTransportKernelMixture
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Averaging the fixed-root comparison over the original names -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {I Y : Type*} [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Y]

private def deletionOriginalNameKernel (P : I → Measure Y) : Kernel I Y where
  toFun := P
  measurable' := measurable_of_countable _

private instance isMarkovKernel_deletionOriginalNameKernel (P : I → Measure Y)
    [∀ i, IsProbabilityMeasure (P i)] : IsMarkovKernel (deletionOriginalNameKernel P) :=
  ⟨fun i ↦ inferInstanceAs (IsProbabilityMeasure (P i))⟩

private def deletionOriginalNameLaw (I : Type*) [Fintype I] [MeasurableSpace I] : Measure I :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • Measure.count

private instance isProbabilityMeasure_deletionOriginalNameLaw :
    IsProbabilityMeasure (deletionOriginalNameLaw I) := by
  refine ⟨?_⟩
  rw [deletionOriginalNameLaw, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

omit [Nonempty I] in
private theorem deletionOriginalNameKernel_comp (P : I → Measure Y) :
    deletionOriginalNameKernel P ∘ₘ deletionOriginalNameLaw I =
      (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, P i := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), deletionOriginalNameLaw, lintegral_smul_measure,
    lintegral_count, tsum_fintype, Measure.smul_apply, Measure.finsetSum_apply]
  rfl

/-- The readouts on a fixed original root name may be compared separately.
Uniformly assigning that name afterward preserves their total variation bound. -/
theorem deletionUniformName_totalVariation_le (P Q : I → Measure Y)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] {ε : ℝ≥0∞}
    (hε : ∀ i, ((P i).toSignedMeasure - (Q i).toSignedMeasure).totalVariation univ ≤ ε) :
    let P' := deletionOriginalNameKernel P ∘ₘ deletionOriginalNameLaw I
    let Q' := deletionOriginalNameKernel Q ∘ₘ deletionOriginalNameLaw I
    P' = (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, P i ∧
    Q' = (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Q i ∧
    (P'.toSignedMeasure - Q'.toSignedMeasure).totalVariation univ ≤ ε := by
  intro P' Q'
  refine ⟨deletionOriginalNameKernel_comp P, deletionOriginalNameKernel_comp Q, ?_⟩
  simpa only [measure_univ, mul_one] using deletionKernelMixture_totalVariation_le
    (deletionOriginalNameLaw I) (deletionOriginalNameKernel P) (deletionOriginalNameKernel Q)
    (Filter.Eventually.of_forall hε)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- A uniformly bounded fixed-name signed comparison also bounds the
signed difference after uniformly averaging the original name. -/
theorem deletionUniformSignedName_totalVariation_le (P Q : I → SignedMeasure Y) {ε : ℝ≥0∞}
    (hε : ∀ i, (P i - Q i).totalVariation univ ≤ ε) :
    (((Fintype.card I : ℝ)⁻¹ • ∑ i, P i) - (Fintype.card I : ℝ)⁻¹ • ∑ i, Q i).totalVariation univ ≤ ε := by
  have hCard : 0 < Fintype.card I := Fintype.card_pos
  let c := (Fintype.card I : ℝ)⁻¹
  have hNorm : ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) = (Fintype.card I : ℝ≥0∞)⁻¹ := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ c by dsimp [c]; positivity)]
    exact (ENNReal.ofReal_inv_of_pos (by exact_mod_cast hCard : 0 < (Fintype.card I : ℝ))).trans
      (congrArg Inv.inv (ENNReal.ofReal_natCast _))
  have hDiff : c • (∑ i, P i) - c • (∑ i, Q i) = c • ∑ i, (P i - Q i) := by
    rw [Finset.sum_sub_distrib]
    exact (smul_sub c _ _).symm
  change (c • (∑ i, P i) - c • (∑ i, Q i)).totalVariation univ ≤ ε
  rw [hDiff, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul]
  change (‖c‖₊ : ℝ≥0∞) * (∑ i, (P i - Q i)).variation univ ≤ ε
  rw [hNorm]
  calc
    _ ≤ (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i, ε := by
      apply mul_le_mul' le_rfl
      have h := Measure.le_iff.mp (VectorMeasure.variation_finsetSum_le Finset.univ (fun i ↦ P i - Q i))
        univ MeasurableSet.univ
      rw [Measure.finsetSum_apply] at h
      exact h.trans (Finset.sum_le_sum fun i _ ↦ by simpa only [SignedMeasure.totalVariation_eq_variation] using hε i)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hCard.ne') (ENNReal.natCast_ne_top _), one_mul]

end
end BoseEinstein

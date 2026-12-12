import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Total variation of deletion laws with a common exterior marginal -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

private theorem deletionMixture_integrable_measureReal (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : Kernel Y X) [IsFiniteKernel κ] {s : Set X} (hs : MeasurableSet s) :
    Integrable (fun y ↦ (κ y).real s) ν := by
  apply (integrable_const κ.bound.toReal).mono'
    (κ.measurable_coe hs).ennreal_toReal.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (κ.bound_lt_top.ne) (κ.measure_le_bound y s)

private theorem deletionMixture_signedMeasure_apply (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : Kernel Y X) [IsFiniteKernel κ] {s : Set X} (hs : MeasurableSet s) :
    (κ ∘ₘ ν).toSignedMeasure s = ∫ y, (κ y).real s ∂ν := by
  rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def,
    Measure.bind_apply hs κ.aemeasurable]
  exact (integral_toReal (κ.measurable_coe hs).aemeasurable
    (Filter.Eventually.of_forall fun y ↦ measure_lt_top (κ y) s)).symm

/-- Averaging two conditional laws over the same exterior measure bounds
the total variation of the mixtures by the integral of any pointwise bound
on the conditional total variation. This applies in particular to Markov
kernels. -/
theorem deletionKernelMixture_totalVariation_le_lintegral
    (ν : Measure Y) [IsFiniteMeasure ν] (κ η : Kernel Y X)
    [IsFiniteKernel κ] [IsFiniteKernel η] (ε : Y → ℝ≥0∞)
    (hε : ∀ᵐ y ∂ν, ((κ y).toSignedMeasure - (η y).toSignedMeasure).totalVariation Set.univ ≤ ε y) :
    ((κ ∘ₘ ν).toSignedMeasure - (η ∘ₘ ν).toSignedMeasure).totalVariation Set.univ ≤
      ∫⁻ y, ε y ∂ν := by
  let d := (κ ∘ₘ ν).toSignedMeasure - (η ∘ₘ ν).toSignedMeasure
  let dy (y : Y) := (κ y).toSignedMeasure - (η y).toSignedMeasure
  let w (s : Set X) (y : Y) := (κ y).real s - (η y).real s
  have hd (s : Set X) (hs : MeasurableSet s) : d s = ∫ y, w s y ∂ν := by
    rw [show d s = (κ ∘ₘ ν).toSignedMeasure s - (η ∘ₘ ν).toSignedMeasure s from rfl,
      deletionMixture_signedMeasure_apply ν κ hs, deletionMixture_signedMeasure_apply ν η hs]
    exact (integral_sub (deletionMixture_integrable_measureReal ν κ hs)
      (deletionMixture_integrable_measureReal ν η hs)).symm
  have hdy (s : Set X) (hs : MeasurableSet s) (y : Y) : dy y s = w s y := by
    change (κ y).toSignedMeasure s - (η y).toSignedMeasure s = _
    rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
  change d.totalVariation Set.univ ≤ _
  rw [SignedMeasure.totalVariation_eq_variation]
  refine le_of_not_gt fun h ↦ ?_
  obtain ⟨P, hSub, hDisj, hMeas, hSum⟩ := d.exists_lt_sum_of_lt_variation MeasurableSet.univ h
  apply (not_lt_of_ge ?_) hSum
  calc
    (∑ s ∈ P, ‖d s‖ₑ) ≤ ∑ s ∈ P, ∫⁻ y, ‖w s y‖ₑ ∂ν := by
      apply Finset.sum_le_sum
      intro s hs
      rw [hd s (hMeas s hs)]
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ∑ s ∈ P, ‖w s y‖ₑ ∂ν := by
      rw [lintegral_finsetSum P fun s hs ↦ ?_]
      exact (((κ.measurable_coe (hMeas s hs)).ennreal_toReal.sub
        (η.measurable_coe (hMeas s hs)).ennreal_toReal).enorm)
    _ ≤ ∫⁻ y, ε y ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hε] with y hy
      rw [SignedMeasure.totalVariation_eq_variation] at hy
      calc
        _ = ∑ s ∈ P, ‖dy y s‖ₑ :=
          Finset.sum_congr rfl fun s hs ↦ congrArg enorm (hdy s (hMeas s hs) y).symm
        _ ≤ (dy y).variation Set.univ := (dy y).le_variation MeasurableSet.univ hSub hDisj
        _ ≤ ε y := hy

/-- A uniform conditional error is multiplied by the mass of the common
exterior measure. -/
theorem deletionKernelMixture_totalVariation_le
    (ν : Measure Y) [IsFiniteMeasure ν] (κ η : Kernel Y X)
    [IsFiniteKernel κ] [IsFiniteKernel η] {ε : ℝ≥0∞}
    (hε : ∀ᵐ y ∂ν, ((κ y).toSignedMeasure - (η y).toSignedMeasure).totalVariation Set.univ ≤ ε) :
    ((κ ∘ₘ ν).toSignedMeasure - (η ∘ₘ ν).toSignedMeasure).totalVariation Set.univ ≤
      ε * ν Set.univ := by
  simpa only [lintegral_const] using deletionKernelMixture_totalVariation_le_lintegral ν κ η (fun _ ↦ ε) hε

end
end BoseEinstein

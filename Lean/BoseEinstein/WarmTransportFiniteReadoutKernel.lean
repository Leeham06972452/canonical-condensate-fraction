import BoseEinstein.DeletionTransportProjectedTV
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! A finite uniform mixture of measurable deterministic readouts. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {I E Y : Type*} [Fintype I] [MeasurableSpace E] [MeasurableSpace Y]

def warmTransportFiniteReadoutKernel (read : I → E → Y) (hRead : ∀ i, Measurable (read i)) : Kernel E Y where
  toFun e := (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (read i e)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hRead i)))

instance isMarkovKernel_warmTransportFiniteReadoutKernel [Nonempty I] (read : I → E → Y)
    (hRead : ∀ i, Measurable (read i)) : IsMarkovKernel (warmTransportFiniteReadoutKernel read hRead) := by
  have hCard : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun e ↦ ⟨?_⟩⟩
  change ((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (read i e)) univ = 1
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, Finset.card_univ, nsmul_one]
  exact ENNReal.inv_mul_cancel hCard (ENNReal.natCast_ne_top _)

theorem warmTransportFiniteReadoutKernel_comp [Nonempty I] (read : I → E → Y)
    (hRead : ∀ i, Measurable (read i)) (μ : Measure E) :
    warmTransportFiniteReadoutKernel read hRead ∘ₘ μ =
      (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, μ.map (read i) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  change (∫⁻ e, ((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (read i e)) A ∂μ) = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  rw [lintegral_const_mul']
  · congr 1
    rw [lintegral_finsetSum (Finset.univ : Finset I) (f := fun i e ↦ Measure.dirac (read i e) A)
      (fun i _ ↦ (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hRead i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply (hRead i) hA, ← lintegral_indicator_one (hRead i hA)]
    exact lintegral_congr fun e ↦ by rw [Measure.dirac_apply' _ hA]; rfl
  · apply ne_of_lt (ENNReal.inv_lt_top.mpr _)
    exact_mod_cast Fintype.card_pos (α := I)

theorem warmTransportFiniteReadoutKernel_comp_map
    {D : Type*} [MeasurableSpace D] [Nonempty I] (read : I → E → Y) (read' : I → D → Y)
    (hRead : ∀ i, Measurable (read i)) (hRead' : ∀ i, Measurable (read' i))
    (μ : Measure E) (f : E → D) (hf : Measurable f) (h : ∀ i e, read i e = read' i (f e)) :
    warmTransportFiniteReadoutKernel read hRead ∘ₘ μ =
      warmTransportFiniteReadoutKernel read' hRead' ∘ₘ μ.map f := by
  rw [warmTransportFiniteReadoutKernel_comp, warmTransportFiniteReadoutKernel_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_map (hRead' i) hf]
  exact congrArg (fun g ↦ μ.map g) (funext (h i))

theorem warmTransportFiniteReadoutKernel_signed [Nonempty I] (read : I → E → Y)
    (hRead : ∀ i, Measurable (read i)) (μ : Measure E) [IsFiniteMeasure μ] :
    (warmTransportFiniteReadoutKernel read hRead ∘ₘ μ).toSignedMeasure =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, μ.toSignedMeasure.map (read i) := by
  ext A hA
  let P (i : I) := μ.map (read i)
  have hMap (i : I) : μ.toSignedMeasure.map (read i) A = (P i A).toReal := by
    rw [VectorMeasure.map_apply _ (hRead i) hA, Measure.toSignedMeasure_apply_measurable (hRead i hA),
      Measure.real_def, Measure.map_apply (hRead i) hA]
  rw [Measure.toSignedMeasure_apply_measurable hA, Measure.real_def, warmTransportFiniteReadoutKernel_comp,
    Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, ENNReal.toReal_mul, _root_.smul_apply, smul_eq_mul]
  rw [show ((Fintype.card I : ℝ≥0∞)⁻¹).toReal = (Fintype.card I : ℝ)⁻¹ by simp]
  congr 1
  have (i : I) : IsFiniteMeasure (P i) := inferInstanceAs (IsFiniteMeasure (μ.map (read i)))
  rw [ENNReal.toReal_sum (fun i _ ↦ (measure_lt_top (P i) A).ne)]
  let ev : SignedMeasure Y →+ ℝ :=
    { toFun := fun μ ↦ μ A, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change (∑ i, (P i A).toReal) = ev (∑ i, μ.toSignedMeasure.map (read i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hMap i).symm

end
end BoseEinstein

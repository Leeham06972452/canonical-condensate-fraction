import BoseEinstein.DeletionTransportKernelMixture

/-! # Sampling the endpoint label before deleting its position -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Y I : Type*} [MeasurableSpace E] [MeasurableSpace Y] [Fintype I]

/-- The endpoint intensity is the sum of the available deletion masses. -/
def deletionLabelWeight (w : I → E → ℝ) (e : E) : ℝ := ∑ i, w i e

theorem measurable_deletionLabelWeight {w : I → E → ℝ} (hw : ∀ i, Measurable (w i)) :
    Measurable (deletionLabelWeight w) :=
  Finset.measurable_sum _ fun i _ ↦ hw i

/-- Draw the endpoint label proportionally to its available deletion mass,
and then use its conditional law on the common remainder space. The
fallback fills the zero-mass fibres. -/
def deletionEndpointSampler (K : I → Kernel E Y) (fallback : Kernel E Y)
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) : Kernel E Y where
  toFun e := if deletionLabelWeight w e = 0 then fallback e else
    ∑ i, ENNReal.ofReal (w i e / deletionLabelWeight w e) • K i e
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [apply_ite (fun μ : Measure Y ↦ μ A), Measure.finsetSum_apply,
      Measure.smul_apply, smul_eq_mul]
    refine (fallback.measurable_coe hA).ite
      (measurableSet_eq_fun (measurable_deletionLabelWeight hw) measurable_const) ?_
    exact Finset.measurable_sum _ fun i _ ↦
      (((hw i).div (measurable_deletionLabelWeight hw)).ennreal_ofReal).mul ((K i).measurable_coe hA)

private theorem deletionEndpointSampler_apply (K : I → Kernel E Y) (fallback : Kernel E Y)
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) (e : E) (A : Set Y) :
    deletionEndpointSampler K fallback w hw e A =
      if deletionLabelWeight w e = 0 then fallback e A else
        ∑ i, ENNReal.ofReal (w i e / deletionLabelWeight w e) * K i e A := by
  classical
  change (if deletionLabelWeight w e = 0 then fallback e else
    ∑ i, ENNReal.ofReal (w i e / deletionLabelWeight w e) • K i e) A = _
  simp only [apply_ite (fun μ : Measure Y ↦ μ A), Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]

/-- The normalized endpoint sampler is a Markov kernel. -/
theorem isMarkovKernel_deletionEndpointSampler (K : I → Kernel E Y) (fallback : Kernel E Y)
    [∀ i, IsMarkovKernel (K i)] [IsMarkovKernel fallback]
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) (h₀ : ∀ i e, 0 ≤ w i e) :
    IsMarkovKernel (deletionEndpointSampler K fallback w hw) := by
  classical
  refine ⟨fun e ↦ ⟨?_⟩⟩
  rw [deletionEndpointSampler_apply]
  by_cases h : deletionLabelWeight w e = 0
  · simp [h]
  · have hSum : 0 ≤ deletionLabelWeight w e := Finset.sum_nonneg fun i _ ↦ h₀ i e
    simp only [h, ite_false, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (h₀ i e) hSum),
      ← Finset.sum_div]
    change ENNReal.ofReal (deletionLabelWeight w e / deletionLabelWeight w e) = 1
    rw [div_self h, ENNReal.ofReal_one]

theorem deletionLabelWeight_mul_endpointSampler (K : I → Kernel E Y) (fallback : Kernel E Y)
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) (h₀ : ∀ i e, 0 ≤ w i e)
    (e : E) (A : Set Y) :
    ENNReal.ofReal (deletionLabelWeight w e) * deletionEndpointSampler K fallback w hw e A =
      ∑ i, ENNReal.ofReal (w i e) * K i e A := by
  classical
  rw [deletionEndpointSampler_apply]
  by_cases h : deletionLabelWeight w e = 0
  · have hz (i : I) : w i e = 0 := by
      apply le_antisymm _ (h₀ i e)
      calc
        w i e ≤ deletionLabelWeight w e :=
          Finset.single_le_sum (fun j _ ↦ h₀ j e) (Finset.mem_univ i)
        _ = 0 := h
    simp [h, hz]
  · have hSum : 0 < deletionLabelWeight w e :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ h₀ i e) (Ne.symm h)
    rw [ite_eq_right h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← ENNReal.ofReal_mul hSum.le, mul_div_cancel₀ _ h]

/-- Drawing in proportion to the label masses under their total
environment weight recovers exactly the unnormalized deletion mixture. -/
theorem deletionEndpointSampler_comp_withDensity
    (ν : Measure E) (K : I → Kernel E Y) (fallback : Kernel E Y)
    (w : I → E → ℝ) (hw : ∀ i, Measurable (w i)) (h₀ : ∀ i e, 0 ≤ w i e) :
    deletionEndpointSampler K fallback w hw ∘ₘ
        ν.withDensity (fun e ↦ ENNReal.ofReal (deletionLabelWeight w e)) =
      ∑ i, K i ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (w i e)) := by
  classical
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_withDensity_eq_lintegral_mul _
    (measurable_deletionLabelWeight hw).ennreal_ofReal ((deletionEndpointSampler K fallback w hw).measurable_coe hA),
    Measure.finsetSum_apply]
  change (∫⁻ e, ENNReal.ofReal (deletionLabelWeight w e) *
    deletionEndpointSampler K fallback w hw e A ∂ν) = _
  rw [lintegral_congr (deletionLabelWeight_mul_endpointSampler K fallback w hw h₀ · A)]
  rw [lintegral_finsetSum Finset.univ (f := fun i e ↦ ENNReal.ofReal (w i e) * K i e A)
    (fun i _ ↦ (hw i).ennreal_ofReal.mul ((K i).measurable_coe hA))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_withDensity_eq_lintegral_mul _
    (hw i).ennreal_ofReal ((K i).measurable_coe hA)]
  rfl

end
end BoseEinstein

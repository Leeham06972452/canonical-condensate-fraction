import BoseEinstein.WarmTransportAcceptedTerminalVariation

/-! # Unnormalized endpoint kernels and their held marginals -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

/-- Attach the terminal hit intensity to a conditional remainder sampler. -/
def warmTransportIntensityKernel (K : Kernel E Y) {a : E → ℝ} (ha : Measurable a) : Kernel E Y where
  toFun x := ENNReal.ofReal (a x) • K x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ha.ennreal_ofReal.mul (K.measurable_coe hU)

theorem warmTransportIntensityKernel_apply (K : Kernel E Y) {a : E → ℝ} (ha : Measurable a)
    (x : E) (U : Set Y) :
    warmTransportIntensityKernel K ha x U = ENNReal.ofReal (a x) * K x U := rfl

theorem isFiniteKernel_warmTransportIntensityKernel (K : Kernel E Y) [IsMarkovKernel K]
    {a : E → ℝ} (ha : Measurable a) {C : ℝ} (hBound : ∀ x, a x ≤ C) :
    IsFiniteKernel (warmTransportIntensityKernel K ha) := by
  refine ⟨⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun x ↦ ?_⟩⟩
  rw [warmTransportIntensityKernel_apply, measure_univ, mul_one]
  exact ENNReal.ofReal_le_ofReal (hBound x)

theorem warmTransportIntensityKernel_real_univ (K : Kernel E Y) [IsMarkovKernel K]
    {a : E → ℝ} (ha : Measurable a) (x : E) (h₀ : 0 ≤ a x) :
    (warmTransportIntensityKernel K ha x).real univ = a x := by
  rw [measureReal_def, warmTransportIntensityKernel_apply, measure_univ, mul_one,
    ENNReal.toReal_ofReal h₀]

/-- Weighting the conditional readout and weighting the held measure yield
the same physical law. This also applies on a restricted held measure. -/
theorem warmTransportIntensityKernel_comp (ν : Measure E) (K : Kernel E Y)
    {a : E → ℝ} (ha : Measurable a) :
    warmTransportIntensityKernel K ha ∘ₘ ν =
      K ∘ₘ ν.withDensity (fun x ↦ ENNReal.ofReal (a x)) := by
  ext U hU
  rw [Measure.bind_apply hU (warmTransportIntensityKernel K ha).aemeasurable,
    Measure.bind_apply hU K.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ ha.ennreal_ofReal (K.measurable_coe hU)]
  rfl

end
end BoseEinstein

import BoseEinstein.IndependentGaussianQuartic

/-!
# The equality case of the optimal local scattering coefficient

A finite upper bound on the quartic liminf gives the fourth moment of the
condensate amplitude. The exact Gaussian fourth moment then supplies the
sharp coefficient and its equality condition.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- An upper bound on the extended local quartic expectation is at least the
scattering polynomial. Attaining that polynomial fixes the squared modulus
of the condensate amplitude almost surely. -/
theorem localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (b : ℝ≥0) {d E : ℝ}
    (hZ : Measurable Z) (h₂ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (hMean : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = d - (b : ℝ)) (hE : 0 ≤ E)
    (hEnergy : (∫⁻ p, ENNReal.ofReal (‖Z p.1 + p.2‖ ^ 4) ∂μ.prod (circularGaussian b)) ≤
      ENNReal.ofReal E) :
    localScatteringPolynomial (b : ℝ) d ≤ E ∧
      (E = localScatteringPolynomial (b : ℝ) d → ∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = d - (b : ℝ)) := by
  let ν := circularGaussian b
  let W (p : Ω × ℂ) := ‖Z p.1 + p.2‖ ^ 4
  have hW : Measurable W := ((hZ.comp measurable_fst).add measurable_snd).norm.pow_const 4
  have hW₀ : 0 ≤ᵐ[μ.prod ν] W := Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hFinite : (∫⁻ p, ENNReal.ofReal (W p) ∂μ.prod ν) < ∞ := hEnergy.trans_lt ENNReal.ofReal_lt_top
  have hInt : Integrable W (μ.prod ν) := ⟨hW.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hW₀).2 hFinite⟩
  have hZBound : (∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ 4) ∂μ) ≤
      ∫⁻ p, ENNReal.ofReal (W p) ∂μ.prod ν := by
    rw [lintegral_prod _ hW.ennreal_ofReal.aemeasurable]
    refine lintegral_mono fun ω ↦ ?_
    have hMom := circularGaussian_shift_fourth b (Z ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hMom.1
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _), hMom.2]
    exact ENNReal.ofReal_le_ofReal
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  have h₄ : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ :=
    ⟨(hZ.norm.pow_const 4).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)).2 (hZBound.trans_lt hFinite)⟩
  have hUpper : (∫ p, W p ∂μ.prod ν) ≤ E := by
    have hBound : ENNReal.ofReal (∫ p, W p ∂μ.prod ν) ≤ ENNReal.ofReal E :=
      (ofReal_integral_eq_lintegral_ofReal hInt hW₀).le.trans hEnergy
    have h₀ : 0 ≤ ∫ p, W p ∂μ.prod ν := integral_nonneg_of_ae hW₀
    simpa only [ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal hE] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  have hLower := localGaussianQuartic_ge_scatteringPolynomial μ Z b hZ h₂ h₄ hMean
  refine ⟨hLower.trans hUpper, fun hEq ↦ ?_⟩
  rw [hEq] at hUpper
  exact (localGaussianQuartic_eq_scatteringPolynomial_iff μ Z b hZ h₂ h₄ hMean).1
    (le_antisymm hUpper hLower)

end
end BoseEinstein

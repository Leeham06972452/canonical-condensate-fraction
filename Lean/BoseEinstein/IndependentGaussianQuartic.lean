import BoseEinstein.CircularGaussianQuartic

/-!
# Local quartic energy for independent condensate and thermal noise

On the product of the amplitude law and the circular Gaussian law, the
quartic energy exceeds the scattering polynomial by the variance in the
squared condensate amplitude.
-/

namespace BoseEinstein

open MeasureTheory
open scoped NNReal

noncomputable section

private theorem norm_add_fourth_le {E : Type*} [NormedAddCommGroup E] (z x : E) :
    ‖z + x‖ ^ 4 ≤ 8 * (‖z‖ ^ 4 + ‖x‖ ^ 4) := by
  let a := ‖z‖
  let b := ‖x‖
  have h : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (a - b)]
  calc
    _ ≤ (a + b) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z x) 4
    _ = ((a + b) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]

private theorem integral_independent_circularGaussian_shift_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) (b : ℝ≥0)
    (hZ : Measurable Z) (h₂ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (h₄ : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ) :
    (∫ p, ‖Z p.1 + p.2‖ ^ 4 ∂μ.prod (circularGaussian b)) =
      (∫ ω, ‖Z ω‖ ^ 4 ∂μ) + 4 * (b : ℝ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) + 2 * (b : ℝ) ^ 2 := by
  let ν := circularGaussian b
  have hNoise : Integrable (fun x : ℂ ↦ ‖x‖ ^ 4) ν := by
    simpa only [zero_add] using (circularGaussian_shift_fourth b 0).1
  have hBound : Integrable (fun p ↦ 8 * (‖Z p.1‖ ^ 4 + ‖p.2‖ ^ 4)) (μ.prod ν) :=
    ((h₄.comp_fst ν).add (hNoise.comp_snd μ)).const_mul 8
  have hInt : Integrable (fun p ↦ ‖Z p.1 + p.2‖ ^ 4) (μ.prod ν) := by
    have hMeas : Measurable (fun p : Ω × ℂ ↦ ‖Z p.1 + p.2‖ ^ 4) := by fun_prop
    refine hBound.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact norm_add_fourth_le (Z p.1) p.2
  change (∫ p, ‖Z p.1 + p.2‖ ^ 4 ∂μ.prod ν) = _
  rw [integral_prod _ hInt]
  have hMom (ω : Ω) : (∫ x, ‖Z ω + x‖ ^ 4 ∂ν) =
      ‖Z ω‖ ^ 4 + 4 * (b : ℝ) * ‖Z ω‖ ^ 2 + 2 * (b : ℝ) ^ 2 :=
    (circularGaussian_shift_fourth b (Z ω)).2
  simp_rw [hMom]
  have hLin := h₂.const_mul (4 * (b : ℝ))
  have hConst : Integrable (fun _ : Ω ↦ 2 * (b : ℝ) ^ 2) μ := integrable_const _
  have hAdd := integral_add (h₄.add hLin) hConst
  simp only [Pi.add_apply] at hAdd
  rw [hAdd, integral_add h₄ hLin, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The limit quartic energy of an independent circular Gaussian and
condensate amplitude attains the local coefficient exactly when the
squared amplitude equals the condensate density almost surely. -/
theorem localGaussianQuartic_eq_scatteringPolynomial_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) (b : ℝ≥0) {d : ℝ}
    (hZ : Measurable Z) (h₂ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (h₄ : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ)
    (hMean : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = d - (b : ℝ)) :
    ((∫ p, ‖Z p.1 + p.2‖ ^ 4 ∂μ.prod (circularGaussian b)) =
      localScatteringPolynomial (b : ℝ) d) ↔ ∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = d - (b : ℝ) := by
  rw [integral_independent_circularGaussian_shift_fourth μ Z b hZ h₂ h₄, hMean]
  exact coherentQuartic_eq_localScatteringPolynomial_iff μ Z h₂ h₄ hMean

/-- The sharp quartic lower bound in the same product representation. -/
theorem localGaussianQuartic_ge_scatteringPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℂ) (b : ℝ≥0) {d : ℝ}
    (hZ : Measurable Z) (h₂ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (h₄ : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ)
    (hMean : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = d - (b : ℝ)) :
    localScatteringPolynomial (b : ℝ) d ≤ ∫ p, ‖Z p.1 + p.2‖ ^ 4 ∂μ.prod (circularGaussian b) := by
  rw [integral_independent_circularGaussian_shift_fourth μ Z b hZ h₂ h₄, hMean,
    coherentQuartic_eq_localScatteringPolynomial_add_variance μ Z h₂ h₄ hMean]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)

end
end BoseEinstein

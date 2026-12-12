import BoseEinstein.ThermalCovarianceFourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The continuum covariance for terminal-window intensities
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

noncomputable section

/-- The massless thermal spectral density in physical momentum units. -/
def terminalThermalSpectralDensity (β : ℝ) (p : Position) : ℝ :=
  boseOccupation (continuumIdealGap β 0 (WithLp.ofLp p)) / (2 * Real.pi) ^ 3

theorem terminalThermalSpectralDensity_nonneg {β : ℝ} (hβ : 0 < β) (p : Position) :
    0 ≤ terminalThermalSpectralDensity β p := by
  apply div_nonneg
  · exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le
      (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl))))
  · positivity

theorem integrable_terminalThermalSpectralDensity {β : ℝ} (hβ : 0 < β) :
    Integrable (terminalThermalSpectralDensity β) := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  apply ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb e.measurableEmbedding).1
  exact (integral_continuumIdealBose hβ).1.div_const _

theorem integral_terminalThermalSpectralDensity {β : ℝ} (hβ : 0 < β) :
    (∫ p, terminalThermalSpectralDensity β p) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp e.measurableEmbedding
    (terminalThermalSpectralDensity β)]
  change (∫ p : Fin 3 → ℝ, boseOccupation (continuumIdealGap β 0 p) / (2 * Real.pi) ^ 3) = _
  rw [integral_div, (integral_continuumIdealBose hβ).2, mul_div_cancel_left₀]
  positivity

/-- The physical two-point covariance. The sign gives the phase
`exp (i p · x)` for the covariance of the conjugated field at the origin
with the field at displacement `x`. -/
def terminalThermalTwoPoint (β : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  thermalFourierAmplitude (fun p ↦ (terminalThermalSpectralDensity β p : ℂ)) (-x)

theorem terminalThermalTwoPoint_eq_integral (β : ℝ) (x : Fin 3 → ℝ) :
    terminalThermalTwoPoint β x = ∫ p : Position,
      Complex.exp ((↑⟪p, WithLp.toLp 2 x⟫_ℝ : ℂ) * Complex.I) *
        (terminalThermalSpectralDensity β p : ℂ) := by
  rw [terminalThermalTwoPoint, thermalFourierAmplitude_eq]
  simp [inner_neg_right, smul_eq_mul]

theorem terminalThermalTwoPoint_zero {β : ℝ} (hβ : 0 < β) :
    terminalThermalTwoPoint β 0 = ↑(zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) := by
  rw [terminalThermalTwoPoint_eq_integral]
  simp [integral_complex_ofReal, integral_terminalThermalSpectralDensity hβ]

theorem continuous_terminalThermalTwoPoint {β : ℝ} (hβ : 0 < β) :
    Continuous (terminalThermalTwoPoint β) :=
  (continuous_thermalFourierAmplitude (integrable_terminalThermalSpectralDensity hβ).ofReal).comp
    continuous_neg

theorem norm_terminalThermalTwoPoint_le {β : ℝ} (hβ : 0 < β) (x : Fin 3 → ℝ) :
    ‖terminalThermalTwoPoint β x‖ ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  have h := norm_thermalFourierAmplitude_le
    (fun p ↦ (terminalThermalSpectralDensity β p : ℂ)) (-x)
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (terminalThermalSpectralDensity_nonneg hβ _),
    integral_terminalThermalSpectralDensity hβ] at h
  exact h

/-- The physical two-point covariance vanishes at spatial infinity. -/
theorem tendsto_terminalThermalTwoPoint (β : ℝ) :
    Tendsto (terminalThermalTwoPoint β) (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let u : ℝˣ := Units.mk0 (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (by positivity)))
  let E : (Fin 3 → ℝ) ≃L[ℝ] Position := e.trans (ContinuousLinearEquiv.smulLeft u)
  let f (p : Position) : ℂ := terminalThermalSpectralDensity β p
  have hF : Tendsto (𝓕 f) (cocompact Position) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact f
  refine (hF.comp E.toHomeomorph.toCocompactMap.cocompact_tendsto').congr' ?_
  apply Eventually.of_forall
  intro x
  change 𝓕 f (E x) = 𝓕 f ((2 * Real.pi)⁻¹ • WithLp.toLp 2 (-x))
  apply congrArg (𝓕 f)
  change (-(2 * Real.pi)⁻¹) • WithLp.toLp 2 x = _
  rw [neg_smul, WithLp.toLp_neg, smul_neg]

/-- The intensity covariance of a constant-amplitude condensate with
independent, centered circular Gaussian fluctuations. -/
def terminalCoherentIntensityCovariance (d : ℝ) (g : ℂ) : ℝ :=
  ‖g‖ ^ 2 + 2 * d * g.re

theorem norm_terminalCoherentIntensityCovariance_le {g : ℂ} {d b : ℝ}
    (hd : 0 ≤ d) (hb : ‖g‖ ≤ b) :
    ‖terminalCoherentIntensityCovariance d g‖ ≤ b ^ 2 + 2 * d * b := by
  unfold terminalCoherentIntensityCovariance
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num) hd), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm g).trans hb) (by positivity)

theorem continuous_terminalCoherentIntensityCovariance (d : ℝ) :
    Continuous (terminalCoherentIntensityCovariance d) :=
  continuous_norm.pow 2 |>.add
    (continuous_const.mul Complex.continuous_re)

theorem tendsto_terminalCoherentIntensityCovariance {E : Type*} [TopologicalSpace E]
    {g : E → ℂ} (d : ℝ) (hg : Tendsto g (cocompact E) (𝓝 0)) :
    Tendsto (fun x ↦ terminalCoherentIntensityCovariance d (g x)) (cocompact E) (𝓝 0) := by
  have h := (continuous_terminalCoherentIntensityCovariance d).continuousAt.tendsto.comp hg
  simpa [terminalCoherentIntensityCovariance, Function.comp_def] using h

end
end BoseEinstein

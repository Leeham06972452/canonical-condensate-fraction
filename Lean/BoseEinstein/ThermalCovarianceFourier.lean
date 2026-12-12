import BoseEinstein.ThermalCovarianceLimit
import BoseEinstein.Model
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Physical Fourier normalization for the Weyl covariance
-/

namespace BoseEinstein

open MeasureTheory Filter Function
open scoped ContDiff FourierTransform InnerProductSpace Topology

noncomputable section

/-- The test Fourier transform in physical momentum units. -/
def thermalFourierAmplitude (f : Position → ℂ) (p : Fin 3 → ℝ) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • WithLp.toLp 2 p)

theorem thermalFourierAmplitude_eq (f : Position → ℂ) (p : Fin 3 → ℝ) :
    thermalFourierAmplitude f p =
      ∫ x : Position, Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) • f x := by
  rw [thermalFourierAmplitude, Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [real_inner_smul_right]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hphase : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, WithLp.toLp 2 p⟫_ℝ) =
      -⟪x, WithLp.toLp 2 p⟫_ℝ := by field_simp [hπ]
  rw [hphase]

theorem continuous_thermalFourierAmplitude {f : Position → ℂ} (hf : Integrable f) :
    Continuous (thermalFourierAmplitude f) := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply hF.comp
  exact (continuous_const : Continuous (fun _ : Fin 3 → ℝ ↦ (2 * Real.pi)⁻¹)).smul
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))

theorem norm_thermalFourierAmplitude_le (f : Position → ℂ) (p : Fin 3 → ℝ) :
    ‖thermalFourierAmplitude f p‖ ≤ ∫ x, ‖f x‖ := by
  rw [thermalFourierAmplitude, Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Circle.norm_smul]
  exact le_rfl

/-- The lattice Bose covariance converges for the squared physical Fourier
amplitude of every integrable test. -/
theorem tendsto_thermalWeylCovariance_fourier {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {β m r R : ι → ℝ} {βlim : ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {f : Position → ℂ} (hf : Integrable f) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l
      (𝓝 (continuumThermalWeylCovariance βlim (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2))) := by
  refine tendsto_thermalWeylCovariance hL hβlim hβ hm hm₀ hr hr₀ hR
    ((continuous_thermalFourierAmplitude hf).norm.pow 2) (sq_nonneg (∫ x, ‖f x‖))
    (fun _ ↦ sq_nonneg _) ?_
  intro p
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_thermalFourierAmplitude_le f p) 2

/-- In particular, the covariance of the paper's smooth compactly supported
test functions converges with the physical `dp / (2π)^3` normalization. -/
theorem tendsto_thermalWeylCovariance_smoothCompactSupport {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {β m r R : ι → ℝ} {βlim : ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l
      (𝓝 (continuumThermalWeylCovariance βlim (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2))) :=
  tendsto_thermalWeylCovariance_fourier hL hβlim hβ hm hm₀ hr hr₀ hR
    (hf.continuous.integrable_of_hasCompactSupport hs)

end
end BoseEinstein

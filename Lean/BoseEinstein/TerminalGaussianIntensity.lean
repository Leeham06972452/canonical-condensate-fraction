import BoseEinstein.CircularGaussianQuartic
import BoseEinstein.TerminalThermalCovariance

/-!
# The two-point intensity moment of a displaced circular Gaussian
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal

noncomputable section

/-- Circular Gaussian two-point projection laws with marginal variance
`b` and mixed covariance `g`. -/
def CircularGaussianPair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℂ) (b : ℝ≥0) (g : ℂ) : Prop :=
  ∀ u v : ℂ, ∃ s : ℝ≥0,
    (s : ℝ) = (‖u‖ ^ 2 + ‖v‖ ^ 2) * (b : ℝ) + 2 * (u * conj v * g).re ∧
      μ.map (fun ω ↦ u * X ω + v * Y ω) = circularGaussian s

theorem CircularGaussianPair.map_left {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} {b : ℝ≥0} {g : ℂ}
    (h : CircularGaussianPair μ X Y b g) : μ.map X = circularGaussian b := by
  obtain ⟨s, hs, hMap⟩ := h 1 0
  have he : s = b := Subtype.ext (by simpa using hs)
  simpa [he] using hMap

private theorem complex_quartic_polarization (z w : ℂ) :
    ‖z + w‖ ^ 4 + ‖z - w‖ ^ 4 + ‖z + Complex.I * w‖ ^ 4 + ‖z - Complex.I * w‖ ^ 4 =
      4 * ‖z‖ ^ 4 + 4 * ‖w‖ ^ 4 + 16 * (‖z‖ ^ 2 * ‖w‖ ^ 2) := by
  simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem circularGaussian_shift_sq (b : ℝ≥0) (z : ℂ) :
    Integrable (fun w ↦ ‖z + w‖ ^ 2) (circularGaussian b) ∧
      (∫ w, ‖z + w‖ ^ 2 ∂circularGaussian b) = ‖z‖ ^ 2 + (b : ℝ) := by
  have h₄ : Integrable (fun w ↦ ‖z + w‖ ^ 4) (circularGaussian b) :=
    (circularGaussian_shift_fourth b z).1
  refine ⟨((integrable_const (1 : ℝ)).add h₄).mono'
    (by fun_prop) ?_, integral_circularGaussian_shift_sq b z⟩
  apply ae_of_all
  intro w
  change ‖‖z + w‖ ^ 2‖ ≤ 1 + ‖z + w‖ ^ 4
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖z + w‖ ^ 2 - 1)]

/-- The intensity mean of a scalar displacement of a circular Gaussian
variable with known law. -/
theorem circularGaussian_displaced_intensity_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℂ) (hX : Measurable X) (b : ℝ≥0)
    (hLaw : μ.map X = circularGaussian b) (z : ℂ) :
    Integrable (fun ω ↦ ‖z + X ω‖ ^ 2) μ ∧
      (∫ ω, ‖z + X ω‖ ^ 2 ∂μ) = ‖z‖ ^ 2 + (b : ℝ) := by
  have h := circularGaussian_shift_sq b z
  rw [← hLaw] at h
  exact ⟨h.1.comp_measurable hX, (integral_map hX.aemeasurable (by fun_prop)).symm.trans h.2⟩

/-- The projected circular Gaussian laws determine the ordinary complex
second moment `E[X * conj Y]`. -/
theorem CircularGaussianPair.integral_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} {b : ℝ≥0} {g : ℂ}
    (h : CircularGaussianPair μ X Y b g) (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun ω ↦ X ω * conj (Y ω)) μ ∧
      (∫ ω, X ω * conj (Y ω) ∂μ) = g := by
  let Z (ω : Ω) := X ω * conj (Y ω)
  have hSq (u v : ℂ) :
      Integrable (fun ω ↦ ‖u * X ω + v * Y ω‖ ^ 2) μ ∧
      (∫ ω, ‖u * X ω + v * Y ω‖ ^ 2 ∂μ) =
        (‖u‖ ^ 2 + ‖v‖ ^ 2) * (b : ℝ) + 2 * (u * conj v * g).re := by
    obtain ⟨s, hs, hLaw⟩ := h u v
    have hF : Measurable (fun ω ↦ u * X ω + v * Y ω) :=
      (measurable_const.mul hX).add (measurable_const.mul hY)
    simpa [hs] using circularGaussian_displaced_intensity_mean μ _ hF s hLaw 0
  have hL : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ ∧ (∫ ω, ‖X ω‖ ^ 2 ∂μ) = (b : ℝ) := by
    simpa using hSq 1 0
  have hR : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ ∧ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) = (b : ℝ) := by
    simpa using hSq 0 1
  have hI : Integrable Z μ := by
    have hZ : Measurable Z := hX.mul (Complex.continuous_conj.measurable.comp hY)
    refine ((hL.1.add hR.1).div_const 2).mono' hZ.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    change ‖Z ω‖ ≤ (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) / 2
    rw [show ‖Z ω‖ = ‖X ω‖ * ‖Y ω‖ from by simp only [Z, norm_mul, Complex.norm_conj]]
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]
  have hRead {F : Ω → ℝ} (hF : Integrable F μ) {R : ℂ → ℝ}
      (hId : ∀ ω, R (Z ω) = (F ω - ‖X ω‖ ^ 2 - ‖Y ω‖ ^ 2) / 2) :
      (∫ ω, R (Z ω) ∂μ) = ((∫ ω, F ω ∂μ) - (b : ℝ) - (b : ℝ)) / 2 := by
    simp_rw [hId]
    have hSub := integral_sub (hF.sub hL.1) hR.1
    simp only [Pi.sub_apply] at hSub
    rw [integral_div, hSub, integral_sub hF hL.1, hL.2, hR.2]
  refine ⟨hI, Complex.ext ?_ ?_⟩
  · change RCLike.re (∫ ω, Z ω ∂μ) = g.re
    rw [← integral_re hI]
    change (∫ ω, (Z ω).re ∂μ) = g.re
    have hP : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ ∧
        (∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ) = (1 + 1) * (b : ℝ) + 2 * g.re := by
      simpa using hSq 1 1
    rw [hRead hP.1 (R := Complex.re) (fun ω ↦ by
      simp only [Z, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring), hP.2]
    ring
  · change RCLike.im (∫ ω, Z ω ∂μ) = g.im
    rw [← integral_im hI]
    change (∫ ω, (Z ω).im ∂μ) = g.im
    have hP : Integrable (fun ω ↦ ‖X ω + Complex.I * Y ω‖ ^ 2) μ ∧
        (∫ ω, ‖X ω + Complex.I * Y ω‖ ^ 2 ∂μ) = (1 + 1) * (b : ℝ) + 2 * g.im := by
      simpa [Complex.mul_re] using hSq 1 Complex.I
    rw [hRead hP.1 (R := Complex.im) (fun ω ↦ by
      simp only [Z, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im]
      ring), hP.2]
    ring

private theorem CircularGaussianPair.shifted_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} {b : ℝ≥0} {g : ℂ}
    (h : CircularGaussianPair μ X Y b g) (hX : Measurable X) (hY : Measurable Y)
    (z u v : ℂ) :
    let s := (‖u‖ ^ 2 + ‖v‖ ^ 2) * (b : ℝ) + 2 * (u * conj v * g).re
    let d := ‖u + v‖ ^ 2 * ‖z‖ ^ 2
    Integrable (fun ω ↦ ‖u * (z + X ω) + v * (z + Y ω)‖ ^ 4) μ ∧
      (∫ ω, ‖u * (z + X ω) + v * (z + Y ω)‖ ^ 4 ∂μ) = d ^ 2 + 4 * s * d + 2 * s ^ 2 := by
  obtain ⟨s, hs, hLaw⟩ := h u v
  let F (ω : Ω) := u * X ω + v * Y ω
  have hF : Measurable F := (measurable_const.mul hX).add (measurable_const.mul hY)
  have hMom := circularGaussian_shift_fourth s ((u + v) * z)
  rw [← hLaw] at hMom
  have hEq (ω : Ω) : u * (z + X ω) + v * (z + Y ω) = (u + v) * z + F ω := by
    dsimp only [F]
    ring
  simp_rw [hEq]
  refine ⟨hMom.1.comp_measurable hF, ?_⟩
  have hMeas : AEStronglyMeasurable (fun w : ℂ ↦ ‖(u + v) * z + w‖ ^ 4) (μ.map F) := by
    fun_prop
  rw [← integral_map hF.aemeasurable hMeas, hMom.2, hs, norm_mul]
  ring

/-- The exact product moment at two points. Polarization uses the fourth
moments of the four circular Gaussian sum and difference projections. -/
theorem CircularGaussianPair.displaced_intensity_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} {b : ℝ≥0} {g : ℂ}
    (h : CircularGaussianPair μ X Y b g) (hX : Measurable X) (hY : Measurable Y) (z : ℂ) :
    Integrable (fun ω ↦ ‖z + X ω‖ ^ 2 * ‖z + Y ω‖ ^ 2) μ ∧
      (∫ ω, ‖z + X ω‖ ^ 2 * ‖z + Y ω‖ ^ 2 ∂μ) =
        (‖z‖ ^ 2 + (b : ℝ)) ^ 2 + terminalCoherentIntensityCovariance (‖z‖ ^ 2) g := by
  let P (ω : Ω) := z + X ω
  let Q (ω : Ω) := z + Y ω
  have h₁ := h.shifted_fourth hX hY z 1 1
  have h₂ := h.shifted_fourth hX hY z 1 (-1)
  have h₃ := h.shifted_fourth hX hY z 1 Complex.I
  have h₄ := h.shifted_fourth hX hY z 1 (-Complex.I)
  have hP := h.shifted_fourth hX hY z 1 0
  have hQ := h.shifted_fourth hX hY z 0 1
  change Integrable (fun ω ↦ ‖P ω‖ ^ 2 * ‖Q ω‖ ^ 2) μ ∧ _
  dsimp only at h₁ h₂ h₃ h₄ hP hQ
  have hPlus : ‖(1 : ℂ) + 1‖ ^ 2 = 4 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  have hPlusI : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  have hMinusI : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [one_mul, ← sub_eq_add_neg, neg_mul, zero_mul, sub_self,
    add_zero, zero_add, norm_neg, norm_one, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
    Complex.norm_I, hPlus, hPlusI, hMinusI] at h₁ h₂ h₃ h₄ hP hQ
  let A (ω : Ω) := ‖P ω + Q ω‖ ^ 4
  let B (ω : Ω) := ‖P ω - Q ω‖ ^ 4
  let C (ω : Ω) := ‖P ω + Complex.I * Q ω‖ ^ 4
  let D (ω : Ω) := ‖P ω - Complex.I * Q ω‖ ^ 4
  let U (ω : Ω) := 4 * ‖P ω‖ ^ 4
  let V (ω : Ω) := 4 * ‖Q ω‖ ^ 4
  have hA : Integrable A μ := h₁.1
  have hB : Integrable B μ := h₂.1
  have hC : Integrable C μ := h₃.1
  have hD : Integrable D μ := h₄.1
  have hU : Integrable U μ := hP.1.const_mul 4
  have hV : Integrable V μ := hQ.1.const_mul 4
  have hExpand : (fun ω ↦ ‖P ω‖ ^ 2 * ‖Q ω‖ ^ 2) =
      fun ω ↦ (A ω + B ω + C ω + D ω - U ω - V ω) / 16 := by
    funext ω
    apply (eq_div_iff (by norm_num : (16 : ℝ) ≠ 0)).2
    dsimp only [A, B, C, D, U, V]
    linarith only [complex_quartic_polarization (P ω) (Q ω)]
  rw [hExpand]
  have hABC := (hA.add hB).add hC
  have hABCD := hABC.add hD
  refine ⟨((hABCD.sub hU).sub hV).div_const 16, ?_⟩
  have hSub₁ := integral_sub hABCD hU
  have hSub₂ := integral_sub (hABCD.sub hU) hV
  have hAdd₁ := integral_add (hA.add hB) hC
  have hAdd₂ := integral_add hABC hD
  simp only [Pi.sub_apply, Pi.add_apply] at hSub₁ hSub₂ hAdd₁ hAdd₂
  rw [integral_div, hSub₂, hSub₁, hAdd₂, hAdd₁, integral_add hA hB]
  simp only [A, B, C, D, U, V, P, Q, integral_const_mul, h₁.2, h₂.2, h₃.2, h₄.2, hP.2, hQ.2]
  simp [Complex.mul_re,
    terminalCoherentIntensityCovariance, Complex.sq_norm, Complex.normSq_apply]
  ring

end
end BoseEinstein

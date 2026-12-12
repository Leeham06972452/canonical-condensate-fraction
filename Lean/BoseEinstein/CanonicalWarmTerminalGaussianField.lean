import BoseEinstein.LocalEquilibriumThermalGaussianCharacteristic
import BoseEinstein.LocalEquilibriumThermalGaussianContinuity
import BoseEinstein.TerminalGaussianCount
import BoseEinstein.TrialUpperMarkedPairs

/-! # Two-point laws of the actual continuous thermal field -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal Topology
open private charFun_circularGaussian from BoseEinstein.TrialUpperMarkedPairs

noncomputable section

local instance : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ

private def thermalProbeMode (x : Position) (p : Fin 3 → ℝ) : ℂ :=
  Complex.exp ((↑⟪x, WithLp.toLp 2 p⟫_ℝ : ℂ) * Complex.I)

private theorem norm_thermalProbeMode (x : Position) (p : Fin 3 → ℝ) :
    ‖thermalProbeMode x p‖ = 1 := by
  simp [thermalProbeMode, Complex.norm_exp, Complex.mul_re]

private theorem thermalProbeMode_conj (x : Position) (p : Fin 3 → ℝ) :
    conj (thermalProbeMode x p) = Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) := by
  simp only [thermalProbeMode, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

private theorem map_thermalComplexGaussian_sum_mul {J : Type*} [Fintype J] [DecidableEq J]
    {β : ℝ} (hβ : 0 < β) (x : J → Position) (a : J → ℂ) :
    let s := (2 * ∫ p, ‖∑ j, a j * thermalProbeMode (x j) p‖ ^ 2 ∂thermalComponentSpectrum β).toNNReal
    (thermalComplexGaussian hβ x).map (fun z ↦ ∑ j, a j * z j) = circularGaussian s := by
  intro s
  let F (z : J → ℂ) := ∑ j, a j * z j
  have hF : Measurable F := by unfold F; fun_prop
  let μ := thermalComplexGaussian hβ x
  let : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  change μ.map F = circularGaussian s
  apply Measure.ext_of_charFun
  ext t
  let c : ℂ := (1 / 2 : ℂ) * Complex.I * t
  let α (j : J) := c * conj (a j)
  have hId (z : J → ℂ) : (↑(inner ℝ (F z) t) : ℂ) * Complex.I =
      ∑ j, (conj (z j) * α j - conj (α j) * z j) := by
    rw [real_inner_comm, Complex.inner]
    simp only [F, Finset.sum_mul, Complex.re_sum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Complex.ext <;>
      simp [α, c, Complex.mul_re, Complex.mul_im] <;> ring
  rw [charFun_circularGaussian, charFun, integral_map hF.aemeasurable (by fun_prop)]
  simp_rw [hId]
  rw [integral_thermalComplexGaussian_weyl hβ x α]
  have hCoeff (p : Fin 3 → ℝ) :
      ‖∑ j, α j * Complex.exp ((↑(-⟪x j, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (‖t‖ ^ 2 / 4) * ‖∑ j, a j * thermalProbeMode (x j) p‖ ^ 2 := by
    simp only [α, ← thermalProbeMode_conj, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, norm_mul,
      Complex.norm_conj, mul_pow]
    dsimp only [c]
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_pow]
    ring
  simp_rw [hCoeff, integral_const_mul]
  congr 1
  rw [show (s : ℝ) = (2 * ∫ p, ‖∑ j, a j * thermalProbeMode (x j) p‖ ^ 2 ∂thermalComponentSpectrum β) from
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))]
  push_cast
  ring

private theorem thermalProbeMode_mul_conj (x y p : Fin 3 → ℝ) :
    thermalProbeMode (WithLp.toLp 2 x) p * conj (thermalProbeMode (WithLp.toLp 2 y) p) =
      thermalProbeMode (WithLp.toLp 2 (x - y)) p := by
  rw [thermalProbeMode_conj, thermalProbeMode, ← Complex.exp_add, thermalProbeMode, WithLp.toLp_sub, inner_sub_left]
  congr 1
  push_cast
  ring

private theorem norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem twoPointSpectralVariance {β : ℝ} (hβ : 0 < β) (x y : Fin 3 → ℝ) (u v : ℂ) :
    2 * (∫ p, ‖u * thermalProbeMode (WithLp.toLp 2 x) p + v * thermalProbeMode (WithLp.toLp 2 y) p‖ ^ 2
      ∂thermalComponentSpectrum β) =
    (‖u‖ ^ 2 + ‖v‖ ^ 2) * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) +
      2 * (u * conj v * terminalThermalTwoPoint β (x - y)).re := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let d (p : Fin 3 → ℝ) := terminalThermalSpectralDensity β (e p)
  have he := PiLp.volume_preserving_toLp (Fin 3)
  have hD : Integrable d :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (integrable_terminalThermalSpectralDensity hβ)
  have hD₀ (p) : 0 ≤ d p := terminalThermalSpectralDensity_nonneg hβ _
  have hDMean : (∫ p, d p) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) :=
    (he.integral_comp e.measurableEmbedding (terminalThermalSpectralDensity β)).trans
      (integral_terminalThermalSpectralDensity hβ)
  let A (p : Fin 3 → ℝ) := thermalProbeMode (WithLp.toLp 2 (x - y)) p * (d p : ℂ)
  have hMode : Continuous (thermalProbeMode (WithLp.toLp 2 (x - y))) := by
    unfold thermalProbeMode
    fun_prop
  have hA : Integrable A := by
    refine hD.mono' (hMode.measurable.aemeasurable.mul hD.ofReal.aemeasurable).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro p
    change ‖thermalProbeMode (WithLp.toLp 2 (x - y)) p * (d p : ℂ)‖ ≤ d p
    simp only [norm_mul, norm_thermalProbeMode, one_mul, Complex.norm_real, Real.norm_of_nonneg (hD₀ p), le_rfl]
  have hAMean : (∫ p, A p) = terminalThermalTwoPoint β (x - y) := by
    rw [terminalThermalTwoPoint_eq_integral, ← he.integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    change thermalProbeMode (WithLp.toLp 2 (x - y)) p * (d p : ℂ) =
      Complex.exp ((↑⟪WithLp.toLp 2 p, WithLp.toLp 2 (x - y)⟫_ℝ : ℂ) * Complex.I) * (d p : ℂ)
    rw [thermalProbeMode, real_inner_comm]
  let W (p : Fin 3 → ℝ) := ‖u * thermalProbeMode (WithLp.toLp 2 x) p + v * thermalProbeMode (WithLp.toLp 2 y) p‖ ^ 2
  have hW (p) : W p * d p = (‖u‖ ^ 2 + ‖v‖ ^ 2) * d p + 2 * (u * conj v * A p).re := by
    unfold W
    rw [norm_add_sq_complex, norm_mul, norm_mul, norm_thermalProbeMode, norm_thermalProbeMode, mul_one, mul_one]
    rw [show (u * thermalProbeMode (WithLp.toLp 2 x) p) * conj (v * thermalProbeMode (WithLp.toLp 2 y) p) =
      (u * conj v) * thermalProbeMode (WithLp.toLp 2 (x - y)) p by
        rw [← thermalProbeMode_mul_conj, map_mul]; ring]
    unfold A
    simp only [← mul_assoc (u * conj v), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  change 2 * (∫ p, W p ∂thermalComponentSpectrum β) = _
  rw [two_mul_integral_thermalComponentSpectrum_eq_continuumThermalWeylCovariance hβ.le,
    continuumThermalWeylCovariance, ← integral_div]
  have hWeight (p) : boseOccupation (continuumIdealGap β 0 p) * W p / (2 * Real.pi) ^ 3 = W p * d p := by
    unfold d terminalThermalSpectralDensity
    rw [mul_comm _ (W p), mul_div_assoc]
    rfl
  simp_rw [hWeight, hW]
  have hComb := hA.const_mul (u * conj v)
  have hRe : Integrable (fun p ↦ (u * conj v * A p).re) := hComb.re
  have hRead : (∫ p, (u * conj v * A p).re) = (∫ p, u * conj v * A p).re :=
    Complex.reCLM.integral_comp_comm hComb
  rw [integral_add (hD.const_mul _) (hRe.const_mul _), integral_const_mul, hDMean, integral_const_mul,
    hRead, integral_const_mul, hAMean]

/-- The actual continuous thermal field has precisely the two-point
Gaussian laws of the physical decaying Bose covariance. -/
theorem continuousThermalGaussianProbability_terminalGaussianField {β : ℝ} (hβ : 0 < β) :
    TerminalGaussianField (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))
      (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal (terminalThermalTwoPoint β) := by
  intro x y u v
  let pos : Fin 2 → Position := ![WithLp.toLp 2 x, WithLp.toLp 2 y]
  let a : Fin 2 → ℂ := ![u, v]
  let s := (2 * ∫ p, ‖∑ j, a j * thermalProbeMode (pos j) p‖ ^ 2 ∂thermalComponentSpectrum β).toNNReal
  have hb := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le (-(3 / 2 : ℝ)))
  refine ⟨s, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hb]
    unfold s
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))]
    simpa only [Fin.sum_univ_two, pos, a, Matrix.cons_val_zero, Matrix.cons_val_one] using twoPointSpectralVariance hβ x y u v
  · let eval (φ : ContinuousMap Position ℂ) (j : Fin 2) := φ (pos j)
    let F (z : Fin 2 → ℂ) := ∑ j, a j * z j
    have hEval : Measurable eval := .of_eval fun j ↦ ContinuousMap.measurable_eval (pos j)
    have hF : Measurable F := by unfold F; fun_prop
    have hComp : F ∘ eval = fun φ ↦ u * φ (WithLp.toLp 2 x) + v * φ (WithLp.toLp 2 y) := by
      funext φ
      simp only [F, eval, Function.comp_apply, Fin.sum_univ_two, a, pos, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hComp, ← Measure.map_map hF hEval, continuousThermalGaussianProbability_map_coordinates hβ pos]
    exact map_thermalComplexGaussian_sum_mul hβ pos a

end
end BoseEinstein

import BoseEinstein.LocalEquilibriumThermalGaussianContinuity
import BoseEinstein.LocalEquilibriumThermalGaussianCharacteristic
import BoseEinstein.LocalEquilibriumThermalProbeApproximation

/-! # Exact characteristic function of a spatial thermal probe -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

private theorem integral_dyadicThermalProbe_weyl {β : ℝ} (hβ : 0 < β)
    (R n : ℕ) (f : Position → ℂ) :
    (∫ φ, localFieldWeylPhase (dyadicThermalProbe R n f (fun x ↦ conj (φ x)))
        ∂(continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))) =
      Complex.exp ((-2 * ∫ p, ‖dyadicThermalProbe R n f (thermalProbePlaneWave p)‖ ^ 2
        ∂thermalComponentSpectrum β : ℝ) : ℂ) := by
  classical
  let J := ↥(dyadicThermalProbeIndices R n)
  let x (j : J) := dyadicFieldPosition n j
  let a (j : J) := dyadicThermalProbeWeight f n j
  let eval (φ : ContinuousMap Position ℂ) (j : J) := φ (x j)
  let G (z : J → ℂ) := Complex.exp (∑ j, (conj (z j) * a j - conj (a j) * z j))
  have hEval : Measurable eval := .of_eval fun j ↦ ContinuousMap.measurable_eval (x j)
  have hG : Measurable G := by
    unfold G
    refine Complex.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
    have hm : Measurable (fun z : J → ℂ ↦ z j) := measurable_pi_apply j
    exact ((Complex.continuous_conj.measurable.comp hm).mul_const (a j)).sub (hm.const_mul (conj (a j)))
  have hPhase (φ : ContinuousMap Position ℂ) :
      localFieldWeylPhase (dyadicThermalProbe R n f (fun x ↦ conj (φ x))) = G (eval φ) := by
    unfold localFieldWeylPhase dyadicThermalProbe G
    change Complex.exp ((∑ j : J, a j * conj (eval φ j)) -
      conj (∑ j : J, a j * conj (eval φ j))) = _
    rw [map_sum, Finset.sum_sub_distrib]
    simp only [map_mul, Complex.conj_conj, mul_comm]
  simp_rw [hPhase]
  rw [← integral_map hEval.aemeasurable hG.aestronglyMeasurable,
    continuousThermalGaussianProbability_map_coordinates hβ x]
  exact integral_thermalComplexGaussian_weyl hβ x a

/-- The classical characteristic of the integrated continuous thermal
field is the exponential of the negative physical Fourier covariance. -/
theorem integral_continuousThermalGaussian_weyl {β : ℝ} (hβ : 0 < β)
    (R : ℕ) {f : Position → ℂ} (hf : Integrable f)
    (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) :
    (∫ φ, localFieldWeylPhase (continuousFieldProbePairing f φ)
        ∂(continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))) =
      Complex.exp ((-continuumThermalWeylCovariance β (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2) : ℝ) : ℂ) := by
  let ν := thermalComponentSpectrum β
  let _ : IsFiniteMeasure ν := isFiniteMeasure_thermalComponentSpectrum hβ
  let μ : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
  have hA := tendsto_integral_dyadicThermalProbe_weyl R hf hSupport μ
  dsimp only [μ] at hA
  simp_rw [integral_dyadicThermalProbe_weyl hβ R _ f] at hA
  have hCont : Continuous (fun a : ℝ ↦ Complex.exp ((-2 * a : ℝ) : ℂ)) := by fun_prop
  have hB := (hCont.tendsto _).comp (tendsto_dyadicThermalProbe_fourier_covariance R hf hSupport ν)
  have hω := tendsto_nhds_unique hA hB
  change _ = Complex.exp ((-2 * ∫ p, ‖thermalFourierAmplitude f p‖ ^ 2 ∂thermalComponentSpectrum β : ℝ) : ℂ) at hω
  rw [neg_mul, two_mul_integral_thermalComponentSpectrum_eq_continuumThermalWeylCovariance hβ.le] at hω
  exact hω

theorem continuousFieldProbePairing_addConstant (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    (z : ℂ) (φ : ContinuousMap Position ℂ) :
    continuousFieldProbePairing f (addConstantContinuousField (z, φ)) =
      (∫ x, f x) * conj z + continuousFieldProbePairing f φ := by
  unfold continuousFieldProbePairing
  calc
    _ = ∫ x, f x * conj z + f x * conj (φ x) := integral_congr_ae (.of_forall fun x ↦ by
      change f x * conj (z + φ x) = _
      rw [map_add, mul_add])
    _ = _ := by
      rw [integral_add (hf.mul_const _) (integrable_continuousFieldProbePairing_integrand R hf hSupport φ),
        integral_mul_const]

/-- Adding an independent constant complex amplitude multiplies the
integrated spatial characteristic by its zero-mode characteristic. -/
theorem integral_continuousFieldWeylPhase_addConstant (R : ℕ) {f : Position → ℂ}
    (hf : Integrable f) (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (ν : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ν] :
    (∫ φ, localFieldWeylPhase (continuousFieldProbePairing f φ) ∂(μ.prod ν).map addConstantContinuousField) =
      (∫ z, localFieldWeylPhase ((∫ x, f x) * conj z) ∂μ) *
        (∫ φ, localFieldWeylPhase (continuousFieldProbePairing f φ) ∂ν) := by
  have hMeas := continuous_localFieldWeylPhase.measurable.comp
    (measurable_continuousFieldProbePairing R hf hSupport)
  have hInt := integral_map (μ := μ.prod ν) measurable_addConstantContinuousField.aemeasurable
    hMeas.aestronglyMeasurable
  simp only [Function.comp_apply] at hInt
  rw [hInt]
  have hPhase (p : ℂ × ContinuousMap Position ℂ) :
      localFieldWeylPhase (continuousFieldProbePairing f (addConstantContinuousField p)) =
        localFieldWeylPhase ((∫ x, f x) * conj p.1) *
          localFieldWeylPhase (continuousFieldProbePairing f p.2) := by
    have h := continuousFieldProbePairing_addConstant R hf hSupport p.1 p.2
    rw [Prod.mk.eta] at h
    rw [h]
    unfold localFieldWeylPhase
    rw [← Complex.exp_add, map_add]
    congr 1
    ring
  simp_rw [hPhase]
  exact integral_prod_mul (μ := μ) (ν := ν)
    (fun z ↦ localFieldWeylPhase ((∫ x, f x) * conj z))
    (fun φ ↦ localFieldWeylPhase (continuousFieldProbePairing f φ))

theorem localFieldWeylPhase_mul_conj (a z : ℂ) :
    localFieldWeylPhase (a * conj z) = husimiFieldPhase a z := by
  unfold localFieldWeylPhase husimiFieldPhase
  rw [mul_comm a (conj z)]
  congr 1
  apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im]; try ring)

/-- The stationary coherent amplitude with an independent thermal field
has precisely the continuum Weyl coefficient used in the dilute limit. -/
theorem localEquilibriumWeylCoefficient_eq_continuous_field {β : ℝ} (hβ : 0 < β)
    (R : ℕ) {f : Position → ℂ} (hf : Integrable f)
    (hSupport : ∀ x, (R : ℝ) < ‖x‖ → f x = 0) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    localEquilibriumWeylCoefficient μ (continuumThermalWeylCovariance β) f =
      Complex.exp ((-(∫ x, ‖f x‖ ^ 2) / 2 : ℝ) : ℂ) *
        ∫ φ, localFieldWeylPhase (continuousFieldProbePairing f φ)
          ∂(μ.prod (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))).map
            addConstantContinuousField := by
  rw [integral_continuousFieldWeylPhase_addConstant R hf hSupport,
    integral_continuousThermalGaussian_weyl hβ R hf hSupport, localEquilibriumWeylCoefficient,
    thermalFourierAmplitude_zero_eq_integral]
  simp_rw [localFieldWeylPhase_mul_conj]
  rw [sub_eq_add_neg, Complex.ofReal_add, Complex.exp_add]
  ring

end
end BoseEinstein

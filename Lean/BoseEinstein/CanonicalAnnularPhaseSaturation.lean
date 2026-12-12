import BoseEinstein.CanonicalAnnularSaturation
import BoseEinstein.LocalEquilibriumRadiusSaturation

/-! # Sharp phase saturation of weak canonical coherent fields -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open private constantContinuousAmplitude measurable_constantContinuousAmplitude from
  BoseEinstein.CanonicalLocalEquilibriumColdLimit

noncomputable section

theorem localScatteringPolynomial_nonneg_of_thermal_le {b d : ℝ} (hb : 0 ≤ b) (hbd : b ≤ d) :
    0 ≤ localScatteringPolynomial b d := by
  have h : localScatteringPolynomial b d = (d - b) ^ 2 + 4 * b * (d - b) + 2 * b ^ 2 := by
    unfold localScatteringPolynomial
    ring
  rw [h]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb) (sub_nonneg.mpr hbd)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

theorem condensatePhaseLaw_eq_of_warmCoherentQuartic {β d : ℝ} (hβ : 0 < β)
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hRot : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ)
    (h₂ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ)
    (hMean : (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) = d - zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))
    (h₄ : Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) (thermalCoherentAmplitudeLaw hβ μ))
    (hCap : (∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂thermalCoherentAmplitudeLaw hβ μ) ≤
      localScatteringPolynomial (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) d) :
    μ = condensatePhaseLaw (Real.sqrt (d - zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))) := by
  let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  let ν : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
  have hb : 0 ≤ b := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hb' : (b.toNNReal : ℝ) = b := by rw [Real.toNNReal_of_nonneg hb]; rfl
  have hbd : b ≤ d := sub_nonneg.mp (hMean ▸ integral_nonneg fun _ ↦ sq_nonneg _)
  let W (p : ℂ × ℂ) := ENNReal.ofReal (‖p.1 + p.2‖ ^ 4)
  have hW : Measurable W := by fun_prop
  have hEval : ν.map (fun φ : ContinuousMap Position ℂ ↦ φ 0) = circularGaussian b.toNNReal :=
    continuousThermalGaussianProbability_map_eval hβ 0
  have hMap : (μ.prod ν).map (Prod.map id (fun φ : ContinuousMap Position ℂ ↦ φ 0)) =
      μ.prod (circularGaussian b.toNNReal) := by
    rw [← Measure.map_prod_map μ ν measurable_id (ContinuousMap.measurable_eval 0), Measure.map_id, hEval]
  have hEnergy : (∫⁻ p, W p ∂μ.prod (circularGaussian b.toNNReal)) ≤
      ENNReal.ofReal (localScatteringPolynomial (b.toNNReal : ℝ) d) := by
    rw [← hMap, lintegral_map hW (measurable_id.prodMap (ContinuousMap.measurable_eval 0)), hb']
    have hMeas : Measurable (fun φ : ContinuousMap Position ℂ ↦ ENNReal.ofReal (‖φ 0‖ ^ 4)) :=
      ((ContinuousMap.measurable_eval 0).norm.pow_const 4).ennreal_ofReal
    change (∫⁻ p, ENNReal.ofReal (‖addConstantContinuousField p 0‖ ^ 4) ∂μ.prod ν) ≤ _
    rw [← lintegral_map hMeas measurable_addConstantContinuousField]
    change (∫⁻ φ : ContinuousMap Position ℂ, ENNReal.ofReal (‖φ 0‖ ^ 4) ∂thermalCoherentAmplitudeLaw hβ μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal h₄ (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hCap
  obtain ⟨_, hSat⟩ := localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound μ id b.toNNReal
    (E := localScatteringPolynomial (b.toNNReal : ℝ) d) measurable_id h₂ (by simpa only [id_eq, hb'] using hMean)
    (by rw [hb']; exact localScatteringPolynomial_nonneg_of_thermal_le hb hbd) hEnergy
  exact measure_eq_condensatePhaseLaw_of_norm_sq hRot (by simpa only [id_eq, hb'] using hSat rfl)

theorem condensatePhaseLaw_eq_of_coldCoherentQuartic {d : ℝ}
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hRot : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ)
    (h₂ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ)
    (hMean : (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) = d)
    (h₄ : Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) (coldCoherentAmplitudeLaw μ))
    (hCap : (∫ φ : ContinuousMap Position ℂ, ‖φ 0‖ ^ 4 ∂coldCoherentAmplitudeLaw μ) ≤
      localScatteringPolynomial 0 d) :
    μ = condensatePhaseLaw (Real.sqrt d) := by
  have hM : Measurable (fun φ : ContinuousMap Position ℂ ↦ ‖φ 0‖ ^ 4) :=
    (ContinuousMap.measurable_eval 0).norm.pow_const 4
  unfold coldCoherentAmplitudeLaw at h₄ hCap
  rw [integrable_map_measure hM.aestronglyMeasurable measurable_constantContinuousAmplitude.aemeasurable] at h₄
  rw [integral_map measurable_constantContinuousAmplitude.aemeasurable hM.aestronglyMeasurable] at hCap
  change Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) μ at h₄
  change (∫ z : ℂ, ‖z‖ ^ 4 ∂μ) ≤ localScatteringPolynomial 0 d at hCap
  have hTest : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (‖id p.1 + p.2‖ ^ 4)) := by fun_prop
  have hEnergy : (∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖id p.1 + p.2‖ ^ 4) ∂μ.prod (circularGaussian 0)) ≤
      ENNReal.ofReal (localScatteringPolynomial 0 d) := by
    rw [lintegral_prod _ hTest.aemeasurable, circularGaussian_zero]
    have hInner (z : ℂ) : (∫⁻ w : ℂ, ENNReal.ofReal (‖id z + w‖ ^ 4) ∂Measure.dirac 0) =
        ENNReal.ofReal (‖z‖ ^ 4) := by
      rw [lintegral_dirac]
      rw [id_eq, add_zero]
    simp_rw [hInner]
    rw [← ofReal_integral_eq_lintegral_ofReal h₄ (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hCap
  have hd : 0 ≤ d := hMean ▸ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨_, hSat⟩ := localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound μ id 0
    measurable_id h₂ (by simpa only [id_eq, NNReal.coe_zero, sub_zero] using hMean)
    (localScatteringPolynomial_nonneg_of_thermal_le le_rfl hd) hEnergy
  exact measure_eq_condensatePhaseLaw_of_norm_sq hRot (by simpa only [id_eq, NNReal.coe_zero, sub_zero] using hSat rfl)

end
end BoseEinstein

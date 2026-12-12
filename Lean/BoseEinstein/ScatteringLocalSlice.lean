import BoseEinstein.ScatteringAnnulusAverage
import BoseEinstein.ScatteringFrozenWave
import BoseEinstein.ScatteringPerturbation

/-!
# The sharp local scattering estimate on one position slice

The high-momentum gradient and the original interaction bound the
squared shell average of the entire wave. The error terms retain the
potential range, total potential weight and shell radius.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set

noncomputable section

private def scatterShellPoint (p : ℝ × sphere (0 : Position) 1) : Position :=
  p.1 • (p.2 : Position)

private theorem continuous_scatterShellPoint : Continuous scatterShellPoint := by
  unfold scatterShellPoint
  fun_prop

/-- The spatial probability law obtained by choosing a radius and a
uniform direction. -/
def scatteringShellLaw (μr : Measure ℝ) : Measure Position :=
  (μr.prod positionSphereProbability).map scatterShellPoint

instance (μr : Measure ℝ) [IsProbabilityMeasure μr] : IsProbabilityMeasure (scatteringShellLaw μr) :=
  (Measure.isProbabilityMeasure_map_iff continuous_scatterShellPoint.measurable.aemeasurable).2 inferInstance

private theorem scatteringShellLaw_ae_mem_closedBall {μr : Measure ℝ} [IsProbabilityMeasure μr]
    {a R : ℝ} (ha : 0 ≤ a) (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R) :
    ∀ᵐ x ∂scatteringShellLaw μr, x ∈ closedBall (0 : Position) R := by
  unfold scatteringShellLaw
  refine (ae_map_iff continuous_scatterShellPoint.measurable.aemeasurable
    (p := fun x : Position ↦ x ∈ closedBall (0 : Position) R) measurableSet_closedBall).2 ?_
  have hProd : ∀ᵐ p ∂μr.prod positionSphereProbability, a < p.1 ∧ p.1 ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hSupp
  filter_upwards [hProd] with p hp
  rw [mem_closedBall, dist_zero_right, scatterShellPoint, norm_smul,
    norm_eq_of_mem_sphere p.2, mul_one, Real.norm_of_nonneg (ha.trans hp.1.le)]
  exact hp.2

private theorem integrable_scatteringShellLaw_of_continuous {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R : ℝ} (ha : 0 ≤ a)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R) {G : Position → E} (hG : Continuous G) :
    Integrable G (scatteringShellLaw μr) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Position) R).image hG).isBounded.exists_norm_le
  refine (integrable_const C).mono' hG.measurable.aestronglyMeasurable ?_
  filter_upwards [scatteringShellLaw_ae_mem_closedBall ha hSupp] with x hx
  exact hC (G x) (mem_image_of_mem G hx)

/-- Local scattering after both replacements. The kinetic energy
is that of the high wave, and the potential acts on the full wave. -/
theorem scatteringFrozenWave_slice_ge_averaged {V : ℝ → ℝ} {H F : Position → ℂ}
    {μr : Measure ℝ} [IsProbabilityMeasure μr] {a R r₀ C M₁ M₂ ε : ℝ}
    (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hV : ∀ r, 0 ≤ V r) (hMeas : Measurable V) (hBound : ∀ r, ‖V r‖ ≤ C)
    (hRange : ∀ r, r₀ < r → V r = 0)
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 2 F)
    (hGrad : ∀ x ∈ closedBall (0 : Position) r₀, ‖fderiv ℝ F x‖ ≤ M₁)
    (hM₂ : 0 ≤ M₂)
    (hHess : ∀ x ∈ closedBall (0 : Position) R, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M₂)
    (hSupp : ∀ᵐ r ∂μr, a < r ∧ r ≤ R)
    (hCenter : (∫ x : Position, x ∂scatteringShellLaw μr) = 0)
    (hProfile : ∀ r, a < r → r ≤ R → HasNormalizedScatteringProfile V a r) :
    let K (x : Position) := rescaledKineticCoefficient *
      ∑ j, ‖fderiv ℝ H x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2
    let Q (x : Position) := V ‖x‖ / 2
    let A := ∫ x, H x + F x ∂scatteringShellLaw μr
    (1 - ε) ^ 2 * a * ‖A‖ ^ 2 -
      ((1 - ε) / ε) * ((M₁ * r₀) ^ 2 * (∫ x in ball (0 : Position) R, Q x) +
        (1 - ε) * a * (M₂ * R ^ 2) ^ 2) ≤
      ∫ x in ball (0 : Position) R, (1 - ε) * K x + Q x * ‖H x + F x‖ ^ 2 := by
  let K (x : Position) := rescaledKineticCoefficient *
    ∑ j, ‖fderiv ℝ H x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2
  let Q (x : Position) := V ‖x‖ / 2
  let W (x : Position) := H x + F 0
  let ψ (x : Position) := H x + F x
  let ν := scatteringShellLaw μr
  let μ := (volume : Measure Position).restrict (ball (0 : Position) R)
  have hKc : Continuous K := continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (((hH.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2))
  have hK : Integrable K μ :=
    (hKc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Position) R)).mono_set
      ball_subset_closedBall
  have hQm : Measurable Q := (hMeas.comp continuous_norm.measurable).div_const 2
  have hQb (x : Position) : ‖Q x‖ ≤ C / 2 := by
    dsimp only [Q]
    rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (hBound ‖x‖) (by norm_num)
  have hWeighted {G : Position → ℝ} (hG : Continuous G) : Integrable (fun x ↦ Q x * G x) μ :=
    (integrableOn_bounded_mul_of_isCompact (isCompact_closedBall (0 : Position) R) hQm hQb hG).mono_set
      ball_subset_closedBall
  have hQ : Integrable Q μ := by simpa only [mul_one] using hWeighted (@continuous_const Position ℝ _ _ 1)
  have hw : ContDiff ℝ 1 W := hH.add contDiff_const
  have hψc : Continuous ψ := hH.continuous.add hF.continuous
  have hPos : 0 ≤ᵐ[μ] Q := Eventually.of_forall fun x ↦ div_nonneg (hV ‖x‖) (by norm_num)
  have hNear : ∀ᵐ x ∂μ, Q x ≠ 0 → ‖ψ x - W x‖ ≤ M₁ * r₀ := by
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx₀ : ‖x‖ ≤ r₀ := le_of_not_gt fun hx' ↦ hx (by dsimp only [Q]; rw [hRange ‖x‖ hx', zero_div])
    have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hGrad 0 (mem_closedBall_self hr₀))
    rw [norm_sub_rev]
    exact (norm_frozenWave_sub_original_le_gradient (H := H)
      (hF.differentiable (by norm_num)) hr₀ hGrad (by rwa [mem_closedBall, dist_zero_right])).trans
      (mul_le_mul_of_nonneg_left hx₀ hM₁)
  have hIntRealShell {G : Position → ℝ} (hG : Continuous G) : Integrable G ν :=
    integrable_scatteringShellLaw_of_continuous ha hSupp hG
  have hIntComplexShell {G : Position → ℂ} (hG : Continuous G) : Integrable G ν :=
    integrable_scatteringShellLaw_of_continuous ha hSupp hG
  have hAvg : ‖(∫ x, W x ∂ν) - (∫ x, ψ x ∂ν)‖ ≤ M₂ * R ^ 2 := by
    have h := norm_average_sub_center_le_hessian hF hM₂ hHess (scatteringShellLaw_ae_mem_closedBall ha hSupp)
      (integrable_scatteringShellLaw_of_continuous ha hSupp continuous_id) (hIntComplexShell hF.continuous) hCenter
    have hH₁ := hIntComplexShell hH.continuous
    rw [show (∫ x, W x ∂ν) = (∫ x, H x ∂ν) + F 0 by
      rw [show W = fun x ↦ H x + F 0 by rfl, integral_add hH₁ (integrable_const _),
        integral_const, probReal_univ, one_smul]]
    rw [show (∫ x, ψ x ∂ν) = (∫ x, H x ∂ν) + ∫ x, F x ∂ν from
      integral_add hH₁ (hIntComplexShell hF.continuous), add_sub_add_left_eq_sub, norm_sub_rev]
    exact h
  have hScat := scatteringComplexPositionEnergy_ball_ge_averaged ha hV hMeas hBound hw hSupp hProfile
    ((hIntComplexShell hw.continuous).comp_measurable continuous_scatterShellPoint.measurable)
    ((hIntRealShell (hw.continuous.norm.pow 2)).comp_measurable continuous_scatterShellPoint.measurable)
  have hIntW : (∫ x, W x ∂ν) =
      ∫ p : ℝ × sphere (0 : Position) 1, W (p.1 • (p.2 : Position)) ∂μr.prod positionSphereProbability :=
    integral_map continuous_scatterShellPoint.measurable.aemeasurable hw.continuous.measurable.aestronglyMeasurable
  have hE : (∫ x in ball (0 : Position) R, scatteringComplexPositionEnergyDensity V W x) =
      ∫ x, K x + Q x * ‖W x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    simp only [scatteringComplexPositionEnergyDensity, W, fderiv_add_const, K, Q]
    ring
  rw [← hIntW, hE] at hScat
  exact scatteringSliceEnergy_ge_after_wave_and_average_replacement hε ha hPos hK hQ
    (hWeighted (hψc.norm.pow 2)) (hWeighted (hw.continuous.norm.pow 2)) hNear hAvg hScat

end
end BoseEinstein

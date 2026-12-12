import BoseEinstein.CanonicalSelectedHusimiTranslation
import BoseEinstein.RescaledIdealHeatSeries
import BoseEinstein.ScatteringTrialWeylNumberMoments

/-! The displaced reference density is the massive ideal density plus the squared shift. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal
open private scatteringTorusCoxKernel measurable_scatteringTorusCoxKernel
  from BoseEinstein.ScatteringTrialFullGaussianPosition
open private scatteringTorusOrbital_norm_sq memLp_scatteringTorusOrbital_shift_norm_sq
  from BoseEinstein.ScatteringTrialGaussianIntensityMoments

noncomputable section

private theorem scatteringModeCoherentLaw_map_neg (q : ℝ) :
    (scatteringModeCoherentLaw q).map (fun z : ℂ ↦ -z) = scatteringModeCoherentLaw q := by
  let s := Real.sqrt (q / (1 - q))
  let μ := numberStateHusimiMeasure 0
  have hμ : μ.map (fun z : ℂ ↦ -z) = μ := by
    unfold μ numberStateHusimiMeasure
    exact map_withDensity_of_invariant (Measure.measurePreserving_neg (volume : Measure ℂ))
      (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal (fun z ↦ by
        simp [numberStateHusimiDensity])
  have hs : Measurable (fun z : ℂ ↦ s • z) := by fun_prop
  change (μ.map (fun z : ℂ ↦ s • z)).map (fun z : ℂ ↦ -z) = _
  rw [Measure.map_map measurable_neg hs, show (fun z : ℂ ↦ -z) ∘ (fun z : ℂ ↦ s • z) =
    (fun z : ℂ ↦ s • z) ∘ (fun z : ℂ ↦ -z) from funext (fun z ↦ (smul_neg s z).symm),
    ← Measure.map_map hs measurable_neg, hμ]
  rfl

private theorem measurePreserving_scatteringMassiveCoherentModeLaw_neg (L : SideLength) (β m : ℝ) :
    MeasurePreserving (fun z : Mode → ℂ ↦ -z) (scatteringMassiveCoherentModeLaw L β m)
      (scatteringMassiveCoherentModeLaw L β m) := by
  refine ⟨measurable_neg, ?_⟩
  unfold scatteringMassiveCoherentModeLaw
  change Measure.map (fun (z : Mode → ℂ) k ↦ -z k) _ = _
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg)]
  simp only [scatteringModeCoherentLaw_map_neg]

local instance trialUpperReferenceMeanOrbitalMeasurableSpace (L : SideLength) :
    MeasurableSpace (ScatteringTorusOrbital L) := borel _
local instance trialUpperReferenceMeanOrbitalBorelSpace (L : SideLength) :
    BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

private theorem scatteringTorusOrbital_neg (L : SideLength) (z : Mode → ℂ) :
    scatteringTorusOrbital L (-z) = -scatteringTorusOrbital L z := by
  simp only [scatteringTorusOrbital, Pi.neg_apply, neg_smul, tsum_neg]

private theorem scatteringTorusShift_norm_sq (L : SideLength) {D : ℝ} (hD : 0 ≤ D) :
    ‖scatteringTorusShift L D‖ ^ 2 = D * L.val ^ 3 := by
  rw [scatteringTorusShift, norm_smul, (orthonormal_scatteringTorusMode L).norm_eq_one,
    mul_one, constantOrbitalDisplacement, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg hD (pow_nonneg L.property.le _))]

private theorem scatteringMassiveCoherentVariance_eq_boseOccupation (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (k : Mode) :
    massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k) =
      boseOccupation (idealModeGap L β m k) := by
  have hGap := idealModeGap_nonneg L hβ.le hm.le k
  simpa only [idealGeometricSuccess, sub_sub_cancel, massiveIdealModeWeight] using
    idealGeometricSuccess_mean hGap

set_option maxHeartbeats 1000000 in
/-- Parseval and the thermal mode means evaluate the total centered Gaussian intensity. -/
theorem integral_scatteringTorusOrbital_norm_sq (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    (∫ z, ‖scatteringTorusOrbital L z‖ ^ 2 ∂scatteringMassiveCoherentModeLaw L β m) =
      massiveIdealBoxDensity L β m * L.val ^ 3 := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let F (z : Mode → ℂ) := ‖scatteringTorusOrbital L z‖ ^ 2
  have hM : AEMeasurable F μ := (continuous_norm.pow 2).measurable.comp_aemeasurable
    (aemeasurable_scatteringTorusOrbital L hβ hm)
  have hCoe : (fun z ↦ ENNReal.ofReal (F z)) =ᵐ[μ] fun z ↦ ∑' k, ENNReal.ofReal (‖z k‖ ^ 2) := by
    filter_upwards [ae_memℓp_scatteringMassiveCoherentModeLaw L hβ hm] with z hz
    have hS : Summable (fun k ↦ ‖z k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hz.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [show F z = _ from scatteringTorusOrbital_norm_sq L hz,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hS]
  have hVar (k : Mode) : 0 ≤ massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k) := by
    rw [scatteringMassiveCoherentVariance_eq_boseOccupation L hβ hm k]
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (idealModeGap_nonneg L hβ.le hm.le k)))
  have hInt : Integrable F μ := ⟨hM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2 (by
      rw [lintegral_congr_ae hCoe, lintegral_scatteringMassiveCoherentModeLaw_tsum_norm_sq L hβ hm,
        ← ENNReal.ofReal_tsum_of_nonneg hVar (summable_massiveIdealCoherentVariance L hβ hm)]
      exact ENNReal.ofReal_lt_top)⟩
  rw [← ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _),
    lintegral_congr_ae hCoe, lintegral_scatteringMassiveCoherentModeLaw_tsum_norm_sq L hβ hm,
    ← ENNReal.ofReal_tsum_of_nonneg hVar (summable_massiveIdealCoherentVariance L hβ hm),
    ENNReal.toReal_ofReal (tsum_nonneg hVar)]
  simp_rw [scatteringMassiveCoherentVariance_eq_boseOccupation L hβ hm]
  unfold massiveIdealBoxDensity
  exact (div_mul_cancel₀ _ (pow_ne_zero _ L.property.ne')).symm

set_option maxHeartbeats 1000000 in
/-- The spatial Gaussian intensity has mean equal to the sum of the
massive thermal mean and the squared constant displacement. -/
theorem integral_scatteringTorusOrbital_shift_norm_sq (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    (∫ z, ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
      ∂scatteringMassiveCoherentModeLaw L β m) =
      (D + massiveIdealBoxDensity L β m) * L.val ^ 3 := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let s := scatteringTorusShift L D
  let O := scatteringTorusOrbital L
  let f (z : Mode → ℂ) := ‖s + O z‖ ^ 2
  let g (z : Mode → ℂ) := ‖s - O z‖ ^ 2
  have hf : Integrable f μ := (memLp_scatteringTorusOrbital_shift_norm_sq L hβ hm).integrable (by norm_num)
  have hO : Integrable (fun z ↦ ‖O z‖ ^ 2) μ := by
    have h := (memLp_scatteringTorusOrbital_shift_norm_sq (D := 0) L hβ hm).integrable (by norm_num)
    simpa only [scatteringTorusShift, constantOrbitalDisplacement, zero_mul, Real.sqrt_zero,
      Complex.ofReal_zero, zero_smul, zero_add] using h
  have hNeg := measurePreserving_scatteringMassiveCoherentModeLaw_neg L β m
  have hfg : f ∘ (fun z : Mode → ℂ ↦ -z) = g := by
    funext z
    simp only [Function.comp_apply, f, g, O, scatteringTorusOrbital_neg, sub_eq_add_neg]
  have hg : Integrable g μ := hfg ▸ hNeg.integrable_comp_of_integrable hf
  have hEq : (∫ z, g z ∂μ) = ∫ z, f z ∂μ := by
    rw [← hfg]
    have hMeas : AEStronglyMeasurable f (μ.map (fun z : Mode → ℂ ↦ -z)) :=
      hNeg.map_eq.symm ▸ hf.aestronglyMeasurable
    have hMap := integral_map hNeg.measurable.aemeasurable hMeas
    rw [hNeg.map_eq] at hMap
    exact hMap.symm
  have hPar : (fun z ↦ f z + g z) = fun z ↦ 2 * (‖s‖ ^ 2 + ‖O z‖ ^ 2) := by
    funext z
    exact parallelogram_law_with_norm ℂ s (O z)
  have h := integral_add hf hg
  have hμ : μ.real univ = 1 := by simp [μ, measureReal_def]
  rw [hPar, integral_const_mul, integral_add (integrable_const _) hO, integral_const,
    hμ, one_smul, hEq] at h
  change 2 * (‖scatteringTorusShift L D‖ ^ 2 + ∫ z, ‖scatteringTorusOrbital L z‖ ^ 2 ∂μ) =
    (∫ z, f z ∂μ) + ∫ z, f z ∂μ at h
  rw [scatteringTorusShift_norm_sq L hD, integral_scatteringTorusOrbital_norm_sq L hβ hm, ← add_mul] at h
  change (∫ z, f z ∂μ) = _
  linarith only [h]

private theorem lintegral_coherentPoissonPosition_firstCount {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] :
    (∫⁻ x : CoherentPositionConfiguration Ω, (x.1 : ℝ≥0∞) ∂coherentPoissonPosition ν) = ν univ := by
  let A (x : CoherentPositionConfiguration Ω) := coherentPositionFactorialObservable 1 (fun _ ↦ 1) x
  have hA (x : CoherentPositionConfiguration Ω) : A x = (x.1 : ℝ≥0∞) := by
    dsimp only [A]
    rw [coherentPositionFactorialObservable, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_one]
  simp_rw [← hA]
  rw [show (∫⁻ x, A x ∂coherentPoissonPosition ν) = ∫⁻ _ : Fin 1 → Ω, (1 : ℝ≥0∞)
      ∂Measure.pi (fun _ ↦ ν) from coherentPoissonPosition_factorial ν 1 measurable_const,
    lintegral_const, one_mul, Measure.pi_univ]
  simp

set_option maxHeartbeats 1200000 in
/-- The exact mean of the physical, untilted Weyl particle count. -/
theorem integral_weylDisplacedThermalPosition_count (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    (∫ x : CoherentPositionConfiguration (Torus L), (x.1 : ℝ) ∂weylDisplacedThermalPosition L hβ hm D) =
      (D + massiveIdealBoxDensity L β m) * L.val ^ 3 := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let τ := weylDisplacedThermalPosition L hβ hm D
  let F (z : Mode → ℂ) := ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
  let N (x : CoherentPositionConfiguration (Torus L)) := (x.1 : ℝ)
  have hM : Measurable N := measurable_coherentPosition_of_sectors fun n ↦
    (measurable_const : Measurable fun _ : (Fin n → Torus L) ↦ (n : ℝ))
  have hN : Integrable N τ := ⟨hM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x : CoherentPositionConfiguration (Torus L) ↦
      show 0 ≤ N x from Nat.cast_nonneg x.1))).2
      (lt_top_iff_ne_top.2 (lintegral_weylDisplacedThermalPosition_count_ne_top L hβ hm hD))⟩
  have hF : Integrable F μ := (memLp_scatteringTorusOrbital_shift_norm_sq L hβ hm).integrable (by norm_num)
  have hK : AEMeasurable (fun z ↦ scatteringTorusCoxKernel L
      (scatteringTorusShift L D + scatteringTorusOrbital L z)) μ :=
    (measurable_scatteringTorusCoxKernel L).comp_aemeasurable
      ((continuous_const.add continuous_id).measurable.comp_aemeasurable (aemeasurable_scatteringTorusOrbital L hβ hm))
  have hLin : (∫⁻ x, ENNReal.ofReal (N x) ∂τ) = ∫⁻ z, ENNReal.ofReal (F z) ∂μ := by
    change (∫⁻ x, ENNReal.ofReal (N x) ∂weylDisplacedThermalPosition L hβ hm D) = _
    rw [weylDisplacedThermalPosition_eq_gaussianCox L hβ hm hD, scatteringMassiveGaussianCoxPosition,
      Measure.lintegral_bind hK hM.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro z
    let ν := scatteringMassiveGaussianIntensity L D z
    change (∫⁻ x, ENNReal.ofReal (N x) ∂coherentPoissonPosition ν) = _
    simp_rw [N, ENNReal.ofReal_natCast]
    rw [lintegral_coherentPoissonPosition_firstCount, scatteringMassiveGaussianIntensity_mass_eq]
  have hNR : ∀ x, 0 ≤ N x := fun x ↦ Nat.cast_nonneg x.1
  have hFR : ∀ z, 0 ≤ F z := fun _ ↦ sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hN (Eventually.of_forall hNR),
    ← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hFR)] at hLin
  have hMean := congrArg ENNReal.toReal hLin
  rw [ENNReal.toReal_ofReal (integral_nonneg hNR), ENNReal.toReal_ofReal (integral_nonneg hFR)] at hMean
  exact hMean.trans (integral_scatteringTorusOrbital_shift_norm_sq L hβ hm hD)

end
end BoseEinstein

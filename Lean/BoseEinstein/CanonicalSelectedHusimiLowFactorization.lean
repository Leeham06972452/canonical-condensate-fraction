import BoseEinstein.CanonicalSelectedHusimiLowFourier

/-!
# Physical Husimi factorization with a single low field
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

open private thermalBose_nonneg from BoseEinstein.ThermalCovarianceLimit

variable {b : Box} {v : Interaction}

/-- The measured physical Weyl test is the product of the characteristic
of the single low field and the ideal thermal Gaussian factor, up to
the physical entropy cost and an explicit low Fourier error. -/
theorem SectorSpectralTrial.norm_integral_husimiWeyl_origin_sub_lowField_ideal
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hr : 0 < r)
    {f : Position → ℂ} (hf : Integrable f) (hfm : Integrable (fun x ↦ ‖x‖ * ‖f x‖)) :
    let L := b.side
    let lo (k : weylLowModes L r) := k.val
    let hi (k : thermalAnnulusModes L r R) := k.val
    let M := s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R)
    ‖(∫ z, weylSpatialTest lo hi (fun k ↦ weylProbeCoefficient L f (lo k))
        (fun k ↦ weylProbeCoefficient L f (hi k)) z 0 ∂M) -
      (∫ z, husimiLowFieldCharacteristic L (weylLowModes L r) (thermalFourierAmplitude f 0) z ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
        (ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k *
          occupationGapEnergy (idealModeGap L β m) k.counts) -
          s.entropy + idealDispersionLogPartition (idealModeGap L β m))).toReal) +
      2 * ((r * ∫ x, ‖x‖ * ‖f x‖) * Real.sqrt (b.density +
        (5 * max r (thermalMomentumMesh L) / (2 * Real.pi)) ^ 3)) := by
  dsimp only
  let L := b.side
  let S := weylLowModes L r
  let T := thermalAnnulusModes L r R
  let M := s.selectedHusimiSplitMeasure S T
  let e := Real.exp (-weylAnnulusProbeNormSq L r R f -
    thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2))
  let F := ∫ z, weylSpatialTest (fun k : S ↦ k.val) (fun k : T ↦ k.val)
    (fun k ↦ weylProbeCoefficient L f k) (fun k ↦ weylProbeCoefficient L f k) z 0 ∂M
  let G := ∫ z, Complex.exp (∑ k : S,
    2 * ((conj (z k) * weylProbeCoefficient L f k).im : ℂ) * Complex.I) ∂M.fst
  let H := ∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z ∂M.fst
  have hEntropy := s.norm_integral_husimiWeyl_origin_sub_ideal hs h₀ hβ hm hr (R := R) f
  have hLow := s.norm_integral_husimiLowFourier_sub_field_le hs T hr.le hf hfm
  have he : ‖(e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    have hprobe : 0 ≤ weylAnnulusProbeNormSq L r R f := by
      unfold weylAnnulusProbeNormSq
      positivity
    have hcov : 0 ≤ thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2) := by
      exact div_nonneg (Finset.sum_nonneg (fun k _ ↦ mul_nonneg
        (thermalBose_nonneg (idealModeGap_nonneg L (h₀.le.trans hβ) hm.le k)) (sq_nonneg _)))
        (pow_nonneg L.property.le _)
    linarith only [hprobe, hcov]
  change ‖F - H * (e : ℂ)‖ ≤ _
  calc
    _ = ‖(F - G * (e : ℂ)) + (G - H) * (e : ℂ)‖ := by congr 1; ring
    _ ≤ ‖F - G * (e : ℂ)‖ + ‖(G - H) * (e : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      refine add_le_add hEntropy ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hLow

end
end BoseEinstein


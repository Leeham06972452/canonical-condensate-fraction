import BoseEinstein.PeriodicWeylHusimiFactorization
import BoseEinstein.PhysicalPeriodicWeylProbe

/-!
# Full physical Weyl expectation with the low-field phase and upper Gaussian
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

open private norm_selectedModeCoordinates_le from BoseEinstein.CanonicalPeriodicWeylHighCutoff

variable {b : Box} {v : Interaction}

private theorem exp_half_inner_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : H) :
    ‖Complex.exp (⟪u, u⟫_ℂ / 2)‖ = Real.exp (‖u‖ ^ 2 / 2) := by
  rw [Complex.norm_exp, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Physical nonzero-mode entropy replacement for a genuine position probe.
The bound includes the upper frequency truncation and exactly removes the
Husimi measurement factor from the operator expectation. -/
theorem SectorSpectralTrial.norm_periodicWeylExpectation_physicalProbe_sub_lowField_ideal
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    {β₀ β m r P Rf : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hr : 0 < r) (hrP : r ≤ P)
    {f : Position → ℂ} (hfMeas : Measurable f) (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hf : Integrable f) (hfm : Integrable (fun x ↦ ‖x‖ * ‖f x‖))
    (hR : Rf < b.side.val / 2) (hSupp : ∀ x : Position, Rf < ‖x‖ → f x = 0) :
    let L := b.side
    let S := weylLowModes L r
    let T := thermalAnnulusModes L r P
    let A := S ∪ T
    let α := WithLp.toLp 2 (fun j : A ↦ weylProbeCoefficient L f j)
    let M := s.selectedHusimiSplitMeasure S T
    let V := ∫ x, ‖f x‖ ^ 2
    let D := V - ∑ j : A, ‖weylProbeCoefficient L f j‖ ^ 2
    ‖s.periodicWeylExpectation (physicalCartesianWeylProbe L hfMeas hf₂) -
      Complex.exp (⟪α, α⟫_ℂ / 2) *
      ((∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r P f -
          thermalWeylCovariance L β m r P (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ))‖ ≤
    Real.exp (V / 2) *
      ((2 * Real.sqrt (D + (∫ x, ‖f x‖) ^ 2 * (s.energy / L.val ^ 3) / P ^ 2) + D / 2) +
        (4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
          (ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k *
            occupationGapEnergy (idealModeGap L β m) k.counts) -
            s.entropy + idealDispersionLogPartition (idealModeGap L β m))).toReal) +
        2 * ((r * ∫ x, ‖x‖ * ‖f x‖) * Real.sqrt (b.density +
          (5 * max r (thermalMomentumMesh L) / (2 * Real.pi)) ^ 3)))) := by
  intro L S T A α M V D
  let U := physicalCartesianWeylProbe L hfMeas hf₂
  let U₀ := selectedModeOrbital L A α
  let η := Complex.exp (⟪α, α⟫_ℂ / 2)
  let ζ := Complex.exp (-⟪α, α⟫_ℂ / 2)
  let K := (∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z ∂M.fst) *
    (Real.exp (-weylAnnulusProbeNormSq L r P f -
      thermalWeylCovariance L β m r P (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)
  have hA : A = weylLowModes L P := weylLowModes_union_thermalAnnulusModes L hrP
  have hCoords : selectedModeCoordinates L A U = α := by
    apply WithLp.ofLp_injective
    funext j
    exact cartesianOrbitalMode_physicalCartesianWeylProbe L j hfMeas hf₂ hR hSupp
  have hPr : selectedModeProjection L A U = U₀ := by
    rw [selectedModeProjection, hCoords]
  have hCut := s.norm_periodicWeylExpectation_physicalProbe_cutoff_le hs hfMeas hf₂ hR hSupp (hr.trans_le hrP)
  dsimp only at hCut
  rw [← hA, hPr] at hCut
  have hFactor := s.norm_periodicWeylExpectation_husimi_sub_lowField_ideal hs h₀ hβ hm hr (R := P) hf hfm
  have hη : ‖η‖ ≤ Real.exp (V / 2) := by
    rw [show ‖η‖ = Real.exp (‖α‖ ^ 2 / 2) from exp_half_inner_norm α]
    apply Real.exp_le_exp.mpr
    have hα : ‖α‖ ≤ ‖U‖ := hCoords ▸ norm_selectedModeCoordinates_le L A U
    have hV : ‖U‖ ^ 2 = V := norm_physicalCartesianWeylProbe_sq L hfMeas hf₂ hR hSupp
    rw [← hV]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hα 2) (by norm_num)
  have hUnit : η * ζ = 1 := by
    dsimp only [η, ζ]
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  change ‖s.periodicWeylExpectation U - η * K‖ ≤ _
  have hDiff : s.periodicWeylExpectation U₀ - η * K =
      η * (ζ * s.periodicWeylExpectation U₀ - K) := by rw [mul_sub, ← mul_assoc η ζ, hUnit, one_mul]
  calc
    _ = ‖(s.periodicWeylExpectation U - s.periodicWeylExpectation U₀) +
        (s.periodicWeylExpectation U₀ - η * K)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖s.periodicWeylExpectation U - s.periodicWeylExpectation U₀‖ +
        ‖s.periodicWeylExpectation U₀ - η * K‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [hDiff, norm_mul, mul_add]
      exact add_le_add hCut
        ((mul_le_mul_of_nonneg_right hη (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hFactor (Real.exp_nonneg _)))

end
end BoseEinstein





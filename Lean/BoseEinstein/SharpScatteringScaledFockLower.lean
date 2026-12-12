import BoseEinstein.SharpScatteringPhysicalLower
import BoseEinstein.SharpScatteringPhysicalPotential
import BoseEinstein.SharpScatteringSpectralLower
import BoseEinstein.SharpScatteringHardSphereComparison

/-!
# The rescaled sharp scattering bound on Fock sectors
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The Fourier estimate in the physical normalization, with the bounded
sector operator identified with its isolated-shell quadratic form. -/
theorem exists_sharpScattering_scaledFourier_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {n : ℕ} (v : BoundedRepulsion)
      (P : ℝ) (S : Finset (ModeAssignment (n + 1))) (c : ModeAssignment (n + 1) → ℂ)
      {s l ε : ℝ} (hs : 0 < s), 0 < l → 3 * l ≤ L.val / 2 → s * v.range < l / 2 →
      ∀ {μr : Measure ℝ} [IsProbabilityMeasure μr] {h : Position → ℝ≥0} (hh : Measurable h),
      (∀ x ∉ ball (0 : Position) l, h x = 0) →
      ∀ (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2),
      scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)) →
      (∀ᵐ r ∂μr, r ∈ Ioo (l / 2) l) → ε ∈ Ioo (0 : ℝ) 1 →
      let b := localTorusSliceBox L n
      let ψ : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
      let A := torusScatteringSectorOperator L n l hh univ MeasurableSet.univ B hB
      let a := s * v.scatteringLength
      (1 - ε) ^ 2 * a * (⟪ψ, A ψ⟫_ℂ).re -
        sharpScatteringReplacementError ε C (s * v.sharpScatteringMass)
          (v.localTorusScaled hs).range a l
          (3 ^ 3 * finiteFourierScatteringWeightedMoment b S c P l 0)
          (3 ^ 4 * finiteFourierScatteringWeightedMoment b S c P l 1) ≤
        (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic L P) +
          rescaledKineticCoefficient * (∫ X, (Interaction.bounded (v.localTorusScaled hs)).pairEnergy b X *
            ‖configurationFourierPolynomial b S c X‖ ^ 2) := by
  obtain ⟨C, hC, hLower⟩ := exists_sharpScattering_physicalFourier_lower
  refine ⟨C, hC, ?_⟩
  intro L n v P S c s l ε hs hl hSmall hRange μr hProb h hh hSupport B hB hDensity hAnnulus hε
  let b := localTorusSliceBox L n
  let ψ : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
  let w := v.sharpScatteringPotential hs
  have hSide : l ≤ L.val / 2 := by linarith only [hSmall, hl.le]
  have hWRange : w.range ≤ l := by
    rw [BoundedRepulsion.sharpScatteringPotential_range]
    linarith only [hRange, hl.le]
  have hMass : (∫ x in ball (0 : Position) l, w.value x / 2) ≤ s * v.sharpScatteringMass := by
    simp only [w, BoundedRepulsion.sharpScatteringPotential_value]
    exact v.setIntegral_rescaledSharpScatteringPotential_le hs
  have hAeq := (torusScatteringSectorOperator_spec L hSide hh hSupport B hB hDensity ψ
    (continuous_configurationFourierPolynomial b S c).measurable
    (configurationFourierPolynomial_sum_ae b S c)).2
  have h := hLower L w P S c hl hSmall hWRange
    (mul_nonneg hs.le v.scatteringLength_nonneg_lt_range.1) hε hMass
    (hAnnulus.mono fun r hr ↦ v.sharpScatteringPotential_annulus hs hRange r hr)
    (integral_scatteringShellLaw_position_eq_zero μr)
  dsimp only at h
  rw [show torusScatteringObservable L l μr (configurationFourierPolynomial b S c) = _ from hAeq,
    show w.range = (v.localTorusScaled hs).range from BoundedRepulsion.withAmplitude_range _ _,
    BoundedRepulsion.integral_pairEnergy_sharpScatteringPotential] at h
  exact h

/-- The shell form is zero in the vacuum and given by the isolated-shell
operator in each positive particle sector. -/
def torusScatteringFockOperator (L : SideLength) (l : ℝ) {h : Position → ℝ≥0}
    (hh : Measurable h) (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2) :
    ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩
  | 0 => 0
  | n + 1 => torusScatteringSectorOperator L n l hh univ MeasurableSet.univ B hB

theorem torusScatteringFockOperator_nonneg (L : SideLength) (l : ℝ) {h : Position → ℝ≥0}
    (hh : Measurable h) (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2)
    (n : ℕ) (ψ : ConfigurationL2 ⟨n, L⟩) :
    0 ≤ (⟪ψ, torusScatteringFockOperator L l hh B hB n ψ⟫_ℂ).re := by
  cases n with
  | zero => simp [torusScatteringFockOperator]
  | succ n =>
      change 0 ≤ (⟪ψ, torusScatteringSectorOperator L n l hh univ MeasurableSet.univ B hB ψ⟫_ℂ).re
      rw [torusScatteringSectorOperator, isolatedShellSectorOperator_quadratic]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

set_option maxHeartbeats 1000000 in
/-- The scaled soft-pair estimate on every physical particle-sector form
domain, in the form used by countable spectral averaging. -/
theorem exists_sharpScattering_scaledFock_formBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) (v : BoundedRepulsion) {P s l ε : ℝ} (hs : 0 < s),
      0 ≤ P → 0 < l → 3 * l ≤ L.val / 2 → s * v.range < l / 2 →
      ∀ {μr : Measure ℝ} [IsProbabilityMeasure μr] {h : Position → ℝ≥0} (hh : Measurable h),
      (∀ x ∉ ball (0 : Position) l, h x = 0) →
      ∀ (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2),
      scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)) →
      (∀ᵐ r ∂μr, r ∈ Ioo (l / 2) l) → ε ∈ Ioo (0 : ℝ) 1 → ∀ n,
      SharpScatteringFormBound (.bounded (v.localTorusScaled hs)) (torusScatteringFockOperator L l hh B hB n)
        P l ε C (s * v.sharpScatteringMass) ((v.localTorusScaled hs).range) (s * v.scatteringLength) (3 ^ 3) (3 ^ 4) := by
  obtain ⟨C, hC, hLower⟩ := exists_sharpScattering_scaledFourier_lower
  refine ⟨C, hC, ?_⟩
  intro L v P s l ε hs hP hl hSmall hRange μr hProb h hh hSupport B hB hDensity hAnnulus hε n
  cases n with
  | zero =>
      have hOcc (ψ : ConfigurationL2 ⟨0, L⟩) (g : Mode → ℝ) :
          configurationOccupationExpectation ⟨0, L⟩ ψ g = 0 := by
        simp [configurationOccupationExpectation, occupationGapEnergy_assignment]
      simp [SharpScatteringFormBound, torusScatteringFockOperator, configurationScatteringWeightedMoment,
        hOcc, sharpScatteringReplacementError, Interaction.pairEnergy]
  | succ n =>
      apply SharpScatteringFormBound.of_polynomial (v.localTorusScaled hs) _ hP
      intro S c
      exact hLower L v P S c hs hl hSmall hRange hh hSupport B hB hDensity hAnnulus hε

set_option maxHeartbeats 1000000 in
/-- The normalized free-energy lower bound for the actual inverse-square
scaled bounded interaction and isolated-shell Fock observable. -/
theorem exists_sharpScattering_scaledFock_freeEnergy_lower (v : BoundedRepulsion) {aPhys β₀ D F ε : ℝ}
    (haPhys : 0 < aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {u β l : ℝ} (hu : 0 < u) (hβ : β₀ ≤ β),
      1 ≤ L.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ L.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      (u / aPhys) * v.range < l / 2 →
      ∀ {μr : Measure ℝ} [IsProbabilityMeasure μr] {h : Position → ℝ≥0} (hh : Measurable h),
      (∀ x ∉ ball (0 : Position) l, h x = 0) →
      ∀ (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2),
      scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)) →
      (∀ᵐ r ∂μr, r ∈ Ioo (l / 2) l) →
      ∀ t : FockSpectralTrial L (.bounded (v.localTorusScaled (div_pos hu haPhys))),
      Summable t.weightedSectorEnergy → t.meanParticles / L.val ^ 3 ≤ D →
      t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        (t.sharpScatteringObservableMean (torusScatteringFockOperator L l hh B hB) / L.val ^ 3) -
        C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  obtain ⟨S, hS, hForm⟩ := exists_sharpScattering_scaledFock_formBound
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ := exists_sharpScattering_spectralFreeEnergy_lower
    (G₀ := 3 ^ 3) (H₀ := 3 ^ 4) hβ₀ hD hF hε hS (div_nonneg v.sharpScatteringMass_nonneg haPhys.le)
    (div_nonneg v.range_pos.le haPhys.le) (div_nonneg haV.le haPhys.le)
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro L u β l hu hβ hL hU hul hl hSmall hSize hRange μr hProb h hh hSupport B hB hDensity hAnnulus t hE hN hFree
  let a := (u / aPhys) * v.scatteringLength
  let q := (u / aPhys) * v.sharpScatteringMass
  let r₀ := (u / aPhys) * v.range
  have hs : 0 < u / aPhys := div_pos hu haPhys
  have hP : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.le (hul.trans hl))
  have hqeq : q = (v.sharpScatteringMass / aPhys) * u := by dsimp only [q]; ring
  have hre : r₀ = (v.range / aPhys) * u := by dsimp only [r₀]; ring
  have hae : a = (v.scatteringLength / aPhys) * u := by dsimp only [a]; ring
  have hRatio : a / u = v.scatteringLength / aPhys := by rw [hae, mul_div_cancel_right₀ _ hu.ne']
  have hBound := hForm L v hs hP (hu.trans_le hul) hSmall hRange hh hSupport B hB hDensity hAnnulus hε
  have hResult := hLower L _ t (torusScatteringFockOperator L l hh B hB) hβ hL hu hU hul hl hSize hE hN hFree
    (mul_nonneg hs.le v.sharpScatteringMass_nonneg) hqeq.le (mul_nonneg hs.le v.range_pos.le) hre.le
    (mul_pos hs haV) hae.le (torusScatteringFockOperator_nonneg L l hh B hB) hBound
  rwa [hRatio] at hResult

@[simp] theorem FockSpectralTrial.hardSphereToBounded_sharpScatteringObservableMean
    {L : SideLength} {a : SideLength} (t : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val)
    (A : ∀ n, ConfigurationL2 ⟨n, L⟩ →L[ℂ] ConfigurationL2 ⟨n, L⟩) :
    (t.hardSphereToBounded v hv).sharpScatteringObservableMean A = t.sharpScatteringObservableMean A :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The same normalized scattering lower bound for a hard core of radius
`u`, using a fixed physical comparison repulsion inside the hard core. -/
theorem exists_sharpScattering_hardSphereFock_freeEnergy_lower (v : BoundedRepulsion)
    {aPhys β₀ D F ε : ℝ} (haPhys : 0 < aPhys) (hv : v.range ≤ aPhys) (haV : 0 < v.scatteringLength)
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hF : 0 ≤ F) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {u β l : ℝ} (hu : 0 < u) (hβ : β₀ ≤ β),
      1 ≤ L.val → u ≤ u₀ → u ≤ l → l ≤ 1 → 3 * l ≤ L.val / 2 → u ^ (-(1 / 2 : ℝ)) ≤ L.val →
      (u / aPhys) * v.range < l / 2 →
      ∀ {μr : Measure ℝ} [IsProbabilityMeasure μr] {h : Position → ℝ≥0} (hh : Measurable h),
      (∀ x ∉ ball (0 : Position) l, h x = 0) →
      ∀ (B : ℝ≥0) (hB : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (B : ℝ≥0∞) ^ 2),
      scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)) →
      (∀ᵐ r ∂μr, r ∈ Ioo (l / 2) l) →
      ∀ t : FockSpectralTrial L (.hardSphere ⟨u, hu⟩),
      Summable t.weightedSectorEnergy → t.meanParticles / L.val ^ 3 ≤ D →
      t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u →
      (1 - ε) ^ 2 * (v.scatteringLength / aPhys) *
        (t.sharpScatteringObservableMean (torusScatteringFockOperator L l hh B hB) / L.val ^ 3) -
        C * (l + u ^ 2 / l ^ 3 + u ^ (3 / 16 : ℝ)) ≤
        (t.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β) / u := by
  obtain ⟨C, hC, u₀, hu₀, hLower⟩ := exists_sharpScattering_scaledFock_freeEnergy_lower v haPhys haV hβ₀ hD hF hε
  refine ⟨C, hC, u₀, hu₀, ?_⟩
  intro L u β l hu hβ hL hU hul hl hSmall hSize hRange μr hProb h hh hSupport B hB hDensity hAnnulus t hE hN hFree
  have hs : 0 < u / aPhys := div_pos hu haPhys
  let w := v.localTorusScaled hs
  have hw : w.range ≤ u :=
    (mul_le_mul_of_nonneg_left hv hs.le).trans_eq (div_mul_cancel₀ u haPhys.ne')
  let t' := t.hardSphereToBounded w hw
  have hE' : Summable t'.weightedSectorEnergy :=
    hE.congr fun n ↦ (t.hardSphereToBounded_weightedSectorEnergy w hw n).symm
  have hFree' : t'.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β ≤ F * u := by
    simpa only [t', FockSpectralTrial.hardSphereToBounded_rescaledFreeEnergy] using hFree
  simpa only [t', FockSpectralTrial.hardSphereToBounded_rescaledFreeEnergy,
    FockSpectralTrial.hardSphereToBounded_sharpScatteringObservableMean] using
    hLower L hu hβ hL hU hul hl hSmall hSize hRange hh hSupport B hB hDensity hAnnulus t' hE' hN hFree'

end
end BoseEinstein

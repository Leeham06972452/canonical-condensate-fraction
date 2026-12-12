import BoseEinstein.ExchangeCoarseTiltedMicroReadout
import BoseEinstein.SparseFieldQuarterWeightedEnergy

/-! The translated microscopic count of the exact active quarter-field Gibbs cut. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

set_option maxHeartbeats 1900000 in
/-- In any maximizing quarter-field sector, the translated microscopic
estimate uses the exact active Gibbs state and its physical spectral exchange.
The microscopic width remains free after the comparison constants are fixed. -/
theorem exists_activeQuarter_translatedMultiple_le_of_auxiliary
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {β₀ D Dcoarse e : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hDcoarse : 0 ≤ Dcoarse) (he : 0 ≤ e) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ (b : Box) (H : SideLength) (v vAux : Interaction) (T : Temperature)
        {m p : ℕ} [NeZero m] (S : Finset (Child p)) {K u ε μ nominal : ℝ},
      H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (nominal / 2) ^ 2 →
      u * R₀ ≤ nominal / 4 → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      0 ≤ ε → 0 < nominal → nominal ≤ 1 → LocalTorusComparisonProfile vAux f u R₀ →
      0 < interactionPartitionFunction b v T →
      ∀ (j : Fin (b.particles + 1)) (z : Torus b.side) (s : Finset (Child m))
        (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal),
      let B := b.withParticles j
      let w := sparseProbeQuarterField b.side S ε
      let η := canonicalStaticFieldTiltedLaw B v T w (-1)
      let ν := η.map (fun p ↦ p.2.1.1)
      let E := staticFieldSectorExcess b v T w (-1) μ j
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy B v T →
      E ≤ e * (s.card : ℝ) * K →
      (∀ c : Finset (Child m),
        (∫ X, (localNumber (exchangeCoarseTranslatedRegion b.side z (exchangeCoarseMeshRegion b.side c)) X : ℝ) ∂ν) ≤
          Dcoarse * ((c.card : ℝ) * torusMeshWidth b.side m ^ 3 + E / u)) →
      (∀ U : SectorSpectralTrial B v,
        E = U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) →
        U.RepresentsExchangeCut η →
        ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure vAux K E
          (T.val⁻¹ / rescaledKineticCoefficient) u nominal D z s hn) →
      (∑ i ∈ exchangeCoarseMeshRefinement hn s,
        ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion b.side z (torusMeshCell b.side i)) X : ℝ) ∂ν) ≤
        C * nominal ^ 2 * ((s.card : ℝ) * K ^ 3) := by
  obtain ⟨C, u₀, hC, hu₀, hMicro⟩ := exists_exchangeCoarse_translatedWeightedMultiple_le_of_auxiliaryEnergy
    f hf hf₀ hM hSupp hPos hβ₀ hD hDcoarse he
  refine ⟨C, u₀, hC, hu₀, ?_⟩
  intro b H v vAux T m p _ S K u ε μ nominal hH hu hu' huMesh hRad hβ hK hWidth hWidth' hScale
    hε hl hl₁ hProfile hZ j z s hn B w η ν E hActive hSupport hBudget hCoarse hAux
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hwCont := sparseProbeQuarterField_ae_continuousAt b.side S ε
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side p) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hε x)
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := w) (-1) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b v T hw hwAbs (-1) μ hZ)
  obtain ⟨U, hExact, hCut⟩ := exists_repulsiveGibbsTrial_representsExchangeCut b v T hw hwCont hw₀ hwAbs μ j hZj
  let _ : IsProbabilityMeasure (canonicalLoopMeasure B v T) := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
    (measurable_canonicalStaticFieldOccupation B T hw) (abs_canonicalStaticFieldOccupation_le B T hwAbs) _
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_snd.fst.fst : Measurable (fun p : CanonicalLoopSample B ↦ p.2.1.1)).aemeasurable).2 inferInstance
  have hE := staticFieldSectorExcess_nonneg b v T hw hwAbs (-1) μ j hZj hSupport
  have hAux' := U.exchangeCoarseTranslatedAuxiliary_tiltedCut η hCut H vAux
    K E (T.val⁻¹ / rescaledKineticCoefficient) u nominal D z s hn (hAux U hExact hCut)
  have h := hMicro b.side H ν vAux hH hu hu' huMesh hRad hβ hK hWidth hWidth' hScale hE
    (q := 1) zero_le_one le_rfl hl hl₁ hProfile z s hn
  simp only [one_mul] at h
  exact h hBudget hCoarse hAux'

end
end BoseEinstein

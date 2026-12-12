import BoseEinstein.WarmSelectedQuarterActiveSurfaceExcess
import BoseEinstein.ExchangeFillingPhysicalCollar
import BoseEinstein.ExchangeFillingCanonicalFockPositionNumber
import BoseEinstein.LocalEquilibriumEntropyDefect

/-! The exact repulsive active Gibbs input and its canonical terminal readout. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped ENNReal Topology

noncomputable section

/-- The original active quarter-field sector supplies the canonical spectral
input for the lower exchange, with exact excess and exact terminal counts. -/
theorem exists_exchangeFilling_activeQuarterPhysicalInput (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) {gain : ℝ} (hGain : 0 ≤ gain)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b v T) :
    let w := sparseProbeQuarterField b.side S gain
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    let B := b.withParticles j
    let E := staticFieldSectorExcess b v T w (-1) μ j
    let η := canonicalStaticFieldTiltedLaw B v T w (-1)
    ∃ U : SectorSpectralTrial B v,
      U.canonicalExchangeExcess T μ = E ∧
      U.RepresentsExchangeCut η ∧
      (∀ {Q : Set (Torus b.side)}, MeasurableSet Q →
        (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
          ∫ p, canonicalTerminalCount B Q (fun _ ↦ univ) p ∂η) ∧
      ∀ {Q : Set (Torus b.side)}, MeasurableSet Q →
        (∫⁻ X, localExchangePositionCount Q X ∂U.asFockTrial.exchangePositionMeasure).toReal =
          ∫ p, canonicalTerminalCount B Q (fun _ ↦ univ) p ∂η := by
  intro w hActive B E η
  have hw := sparseProbeQuarterField_measurable b.side S gain
  have hwCont := sparseProbeQuarterField_ae_continuousAt b.side S gain
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hGain
  have hwAbs (x : Torus b.side) : |w x| ≤ gain / (torusMeshWidth b.side m) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hGain x)
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := w) (-1) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b v T hw hwAbs (-1) μ hZ)
  obtain ⟨U, hE, hCut⟩ := exists_repulsiveGibbsTrial_representsExchangeCut b v T hw hwCont hw₀ hwAbs μ j hZj
  have hRead {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
      (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
        ∫ p, canonicalTerminalCount B Q (fun _ ↦ univ) p ∂η :=
    U.integral_exchangePositionMeasure_eq_tiltedTerminalCount T hw hwAbs hZj (-1) hCut hQ
  exact ⟨U, hE.symm, hCut, fun hQ ↦ hRead hQ,
    fun hQ ↦ (U.toReal_lintegral_asFockTrial_positionCount_eq hQ).trans (hRead hQ)⟩

/-- Conversion of the exact sector excess to the units of the lower Gibbs
exchange free-energy balance. -/
theorem SectorSpectralTrial.rescaledActiveQuarterExcess_eq {b : Box} {v : Interaction} {j : ℕ}
    (U : SectorSpectralTrial (b.withParticles j) v) (T : Temperature) (μ : ℝ) :
    let β := T.val⁻¹ / rescaledKineticCoefficient
    let hβ := div_pos (inv_pos.mpr T.property) rescaledKineticCoefficient_pos
    U.asFockTrial.rescaledFreeEnergy (β := β) hβ - rescaledKineticCoefficient * canonicalFreeEnergy b v T +
        (rescaledKineticCoefficient * μ) * ((b.particles : ℝ) - j) =
      rescaledKineticCoefficient * U.canonicalExchangeExcess T μ := by
  intro β hβ
  rw [SectorSpectralTrial.asFockTrial_rescaledFreeEnergy]
  unfold SectorSpectralTrial.canonicalExchangeExcess
  rw [div_mul_eq_mul_div, mul_div_cancel_right₀ _ rescaledKineticCoefficient_pos.ne', inv_inv]
  ring

end
end BoseEinstein

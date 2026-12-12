import BoseEinstein.ExchangeCoarseActiveQuarterMultiple
import BoseEinstein.ExchangeCoarseTranslateSpectralTrial
import BoseEinstein.SparseProbeWarmFixedFineBudget

/-! The actual warm fine-count budgets from a standard-grid native exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

set_option maxHeartbeats 2800000 in
/-- A standard-grid coarse count and comparison exchange on spectral
trials of the active excess suffice for both fine-count budgets of the
unchanged active quarter-field cut. The nominal width and clearance are
chosen before the box and witness. -/
theorem exists_sparseProbeWarm_activeFineCountBudgets_of_nativeExchange
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {W δ β₀ D Dcoarse e : ℝ} (hδ : 0 < δ) (hβ₀ : 0 < β₀)
    (hD : 0 ≤ D) (hDcoarse : 0 ≤ Dcoarse) (he : 0 ≤ e) :
    ∃ nominal r₀ clearance u₀ : ℝ,
      0 < nominal ∧ nominal ≤ 1 ∧ 0 < r₀ ∧ 0 < clearance ∧ 0 < u₀ ∧
      ∀ (b : Box) (A : SideLength) (v vAux : Interaction) (T : Temperature)
        {m n p : ℕ} [NeZero m] (S : Finset (Child p)) {K u ε μ : ℝ}
        (coarse : Finset (Child n)),
      A.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (nominal / 2) ^ 2 →
      u * R₀ ≤ nominal / 4 → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      4 * K ≤ torusMeshWidth b.side n → torusMeshWidth b.side n ≤ W * K →
      (Pairwise fun i j : coarse ↦ 30 * torusMeshWidth b.side n ≤
        torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) →
      0 ≤ ε → LocalTorusComparisonProfile vAux f u R₀ →
      0 < interactionPartitionFunction b v T →
      ∀ (j : Fin (b.particles + 1)),
      let B := b.withParticles j
      let w := sparseProbeQuarterField b.side S ε
      let η := canonicalStaticFieldTiltedLaw B v T w (-1)
      let E := staticFieldSectorExcess b v T w (-1) μ j
      let sub := exchangeCoarseMeshSubdivision b.side m nominal
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy B v T →
      E ≤ e * (coarse.card : ℝ) * K →
      (∀ U : SectorSpectralTrial B v,
        E = U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) →
        ∀ c : Finset (Child m),
          (∫ X, (localNumber (exchangeCoarseMeshRegion b.side c) X : ℝ) ∂U.exchangePositionMeasure) ≤
            Dcoarse * ((c.card : ℝ) * torusMeshWidth b.side m ^ 3 + E / u)) →
      (∀ U : SectorSpectralTrial B v,
        E = U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) →
        ∀ (hn : 0 < sub) (s : Finset (Child m)), coarse.card ≤ s.card →
          ExchangeCoarseTranslatedAuxiliary b.side A U.exchangePositionMeasure vAux K E
            (T.val⁻¹ / rescaledKineticCoefficient) u nominal D 0 s hn) →
      SparseProbeWarmFineCountBudgets b.side coarse (η.map (fun p ↦ p.2.1.1)) r₀ clearance δ := by
  obtain ⟨C, u₀, hC, hu₀, hMicro⟩ := exists_activeQuarter_translatedMultiple_le_of_auxiliary
    f hf hf₀ hM hSupp hPos hβ₀ hD hDcoarse he
  obtain ⟨nominal, r₀, clearance, hl, hl₁, hr₀, hClear, hFine⟩ :=
    exists_sparseProbeWarm_fixedFineCountBudgets (W := W) hC.le hδ
  refine ⟨nominal, r₀, clearance, u₀, hl, hl₁, hr₀, hClear, hu₀, ?_⟩
  intro b A v vAux T m n p _ S K u ε μ coarse hA hu hu' hSmall hRange hβ hK hWidth hWidth' hScale
    hHlo hHhi hSep hε hProfile hZ j B w η E sub hActive hSupport hBudget hCoarse hAux
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hwCont := sparseProbeQuarterField_ae_continuousAt b.side S ε
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side p) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hε x)
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := w) (-1) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b v T hw hwAbs (-1) μ hZ)
  obtain ⟨U, hExact, hCut⟩ := exists_repulsiveGibbsTrial_representsExchangeCut b v T hw hwCont hw₀ hwAbs μ j hZj
  let ν := η.map (fun p ↦ p.2.1.1)
  have hExactShift (P : SectorSpectralTrial B v) (z : Torus b.side)
      (hP : E = P.energy - T.val * P.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val)) :
      E = (P.exchangeTranslated z).energy - T.val * (P.exchangeTranslated z).entropy - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j.val) := by
    simpa only [SectorSpectralTrial.exchangeTranslated_energy, SectorSpectralTrial.exchangeTranslated_entropy] using hP
  refine hFine b.side coarse ν hK hWidth hWidth' hHlo hHhi hSep ?_
  intro hn z s hs
  have hBudget' : E ≤ e * (s.card : ℝ) * K := hBudget.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) he) (by positivity))
  refine hMicro b A v vAux T S hA hu hu' hSmall hRange hβ hK hWidth hWidth' hScale
    hε hl hl₁ hProfile hZ j z s hn hActive hSupport hBudget' ?_ ?_
  · intro c
    let Q := exchangeCoarseMeshRegion b.side c
    have hQ : MeasurableSet Q := measurableSet_exchangeCoarseMeshRegion b.side c
    have hRead := (U.exchangePositionCount_eq_tiltedCut η hCut
      (measurableSet_exchangeCoarseTranslatedRegion b.side z hQ)).1
    have hOrigin := integral_exchangeCoarseChartMeasure_localNumber b.side z U.exchangePositionMeasure hQ
    rw [← hRead, ← hOrigin, ← U.exchangePositionMeasure_exchangeTranslated_eq_chart z]
    exact hCoarse (U.exchangeTranslated z) (hExactShift U z hExact) c
  · intro P hP _
    exact P.exchangeCoarseTranslatedAuxiliary_of_exchangeTranslated z A vAux K E
      (T.val⁻¹ / rescaledKineticCoefficient) u nominal D s hn
      (hAux (P.exchangeTranslated z) (hExactShift P z hP) hn s hs)

end
end BoseEinstein

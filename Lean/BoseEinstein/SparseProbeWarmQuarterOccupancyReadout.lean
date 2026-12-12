import BoseEinstein.SparseProbeWarmQuarterSelectionBudget
import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.SparseFieldWholePeriodCutWeight

/-! Anchor occupancy tests read exactly in the physical repulsive Gibbs state. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

set_option maxHeartbeats 1300000 in
/-- Both actual anchor occupancy tests are traced in the Gibbs state of the
quarter field. The energy excess of this same state is retained for the
local exchange estimates. -/
theorem exists_sparseProbeWarmQuarter_occupancyReadout (b : Box) (a : SideLength) (T : Temperature)
    {n : ℕ} (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let P := b.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw P v T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    ∃ U : SectorSpectralTrial P v,
      staticFieldSectorExcess b v T w (-1) μ j =
        U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) ∧
      (∀ {Q : Set (Torus b.side)}, MeasurableSet Q → ∀ M : ℕ,
        (∫ X, numberTail M (localNumber Q X) ∂ν) =
          ∫ X, numberTail M (localNumber Q X) ∂U.exchangePositionMeasure) ∧
      (∀ {Q : Set (Torus b.side)}, MeasurableSet Q →
        (∫ X, (localMultipleCount Q X : ℝ) ∂ν) = ∫ X, (localMultipleCount Q X : ℝ) ∂U.exchangePositionMeasure) := by
  intro P v w η ν
  have hZj := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le
      (sparseProbeQuarterField_le b.side S hε x)
  obtain ⟨U, hEnergy, hTest⟩ := exists_staticFieldSectorRepulsiveGibbsTrial b a T hw
    (sparseProbeQuarterField_ae_continuousAt b.side S ε) (sparseProbeQuarterField_nonneg b.side S hε)
    hwAbs zero_le_one μ j hZj
  have hRead {g : Configuration P → ℝ} (hg : Measurable g) (hg₀ : ∀ X, 0 ≤ g X)
      (hgMax : ∀ X, g X ≤ (P.particles : ℝ))
      (hgSym : ∀ σ X, g (relabelConfiguration P σ X) = g X) :
      (∫ X, g X ∂ν) = ∫ X, g X ∂U.exchangePositionMeasure := by
    rw [integral_map_of_stronglyMeasurable measurable_snd.fst.fst hg.stronglyMeasurable,
      U.integral_exchangePositionMeasure hg (fun X ↦ (Real.norm_of_nonneg (hg₀ X)).trans_le (hgMax X))]
    exact (hTest hg hg₀ hgMax hgSym).tsum_eq.symm
  refine ⟨U, hEnergy, ?_, ?_⟩
  · intro Q hQ M
    apply hRead ((measurable_numberTail M).comp (measurable_localNumber hQ))
      (fun _ ↦ numberTail_nonneg _ _) (fun X ↦ (numberTail_le_coe _ _).trans ?_)
      (fun σ X ↦ congrArg (numberTail M) (localNumber_relabelConfiguration P Q σ X))
    exact_mod_cast (localNumber_le_card Q X).trans_eq (Fintype.card_fin P.particles)
  · intro Q hQ
    apply hRead (measurable_localMultipleCount_real hQ) (fun _ ↦ Nat.cast_nonneg _) (fun X ↦ ?_) (fun σ X ↦ ?_)
    · exact_mod_cast (localMultipleCount_le_localNumber Q X).trans
        ((localNumber_le_card Q X).trans_eq (Fintype.card_fin P.particles))
    · have hNumber := localNumber_relabelConfiguration P Q σ X
      change (localCellLabels Q (relabelConfiguration P σ X)).card = (localCellLabels Q X).card at hNumber
      simp only [localMultipleCount, hNumber]

end
end BoseEinstein

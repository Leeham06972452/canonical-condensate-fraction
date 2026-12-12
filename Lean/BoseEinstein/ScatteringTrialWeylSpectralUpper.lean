import BoseEinstein.ScatteringTrialWeylNormalizationLimit

/-!
# Normalized physical Weyl spectral upper bound

The actual finite number moment and the marked pair and triple bounds
provide a physical Fock spectral trial with the exact number mean and
finite interacting energy. Its excess over the filtered reference
kinetic term is controlled by the marked expectations.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {L : SideLength} {β m D : ℝ}

set_option maxHeartbeats 1250000 in
theorem exists_weylScatteringFockSpectralTrial_energy_le (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hFits : ∀ w, v = .bounded w → w.range < L.val / 2)
    (hN : (∫⁻ x : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (x.1 : ℝ)
      ∂weylDisplacedThermalPosition L hβ hm D) ≠ ⊤) :
    let μ := weylDisplacedThermalPosition L hβ hm D
    let Z := ∫ x, f.factor x.1 x.2 ^ 2 ∂μ
    (∫⁻ x, ENNReal.ofReal (f.markedPairCost v 1 x.1 x.2) ∂μ) ≤ ENNReal.ofReal (Z * P) →
    (∫⁻ x, ENNReal.ofReal (f.markedTripleCost x.1 x.2) ∂μ) ≤ ENNReal.ofReal (Z * T) →
    ∃ s : FockSpectralTrial L v,
      Summable s.weightedSectorEnergy ∧
      s.meanParticles = (∫ x, f.factor x.1 x.2 ^ 2 * (x.1 : ℝ) ∂μ) / Z ∧
      (∑' n, s.weightedSectorEnergy n) ≤ (∑' p, weylScatteringFilteredColumnBaseline f β m D p) / Z + P + T := by
  intro μ Z hPair hTriple
  have hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z :=
    weylScatteringSectorTrace_hasSum hβ hm f
  obtain ⟨c, hc₀, hc⟩ := exists_pos_le_weylScatteringSectorTrace (L := L) hβ hm D
  have hZ : 0 < Z := hc₀.trans_le ((hc f).trans_eq hTrace.tsum_eq)
  have hNumber := weylScatteringSectorTrace_mul_hasSum hβ hm f (fun n ↦ (n : ℝ)) Nat.cast_nonneg hN
  obtain ⟨hFin, hCost⟩ := f.weyl_localEnergyCost_le_marked hβ hm v zero_le_one hZ hP hT hFits hPair hTriple
  let H := weylScatteringFilteredColumnEnergy_hasSum hβ hm f v hf hFin
  let s := weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber.summable (fun n ↦ H.summable.prod_factor n)
  have hEnergy := weylScatteringFockSpectralTrial_energy_hasSum hβ hm f v hf hZ hTrace hNumber.summable hFin
  refine ⟨s, hEnergy.summable, ?_, ?_⟩
  · have hMean := weylScatteringFockSpectralTrial_meanParticles f v hf hβ hm hZ hTrace hNumber.summable
      (fun n ↦ H.summable.prod_factor n)
    rw [hNumber.tsum_eq] at hMean
    exact hMean
  · rw [show _ = _ from hEnergy.tsum_eq, add_div, add_assoc]
    exact add_le_add_right (by simpa only [one_mul] using hCost) _

end
end BoseEinstein

import BoseEinstein.FockSpectralComparison
import BoseEinstein.LocalExchangeEntropyNumber

/-!
# Physical output free energy at fluctuating particle number

Average the fixed-sector supporting line against the physical output
number law and subtract its number-label entropy.
-/

namespace BoseEinstein

noncomputable section

/-- The physical output free energy inherits the sector supporting line up
to the logarithmic entropy of its particle-number labels. -/
theorem FockSpectralTrial.exchangeSupportingLine_freeEnergy_le {L : SideLength}
    {v : Interaction} (s : FockSpectralTrial L v) (T : Temperature) (j : ℕ)
    {base slope error N deviation sectorError : ℝ}
    (hEnergy : Summable s.weightedSectorEnergy)
    (hDev : HasSum (fun n ↦ s.numberWeight n * |(n : ℝ) - (j : ℝ)|) deviation)
    (hError : HasSum (fun n ↦ s.numberWeight n * |(n : ℝ) - N|) sectorError)
    (hSupport : ∀ n, 0 < s.numberWeight n →
      base + slope * ((n : ℝ) - N) - error * |(n : ℝ) - N| ≤ canonicalFreeEnergy ⟨n, L⟩ v T) :
    base + slope * (s.meanParticles - N) - error * sectorError -
      T.val * (Real.log (1 + deviation) + (1 + 2 * Real.log 2)) ≤ s.freeEnergy T := by
  have hMixture := s.canonicalMixture_freeEnergy_le T hEnergy
  have hNumber := localExchangeNumberEntropy_le_log_deviation j
    s.numberWeight_nonneg s.numberWeight_sum hDev
  have hPoint (n : ℕ) :
      s.numberWeight n * (base + slope * ((n : ℝ) - N) - error * |(n : ℝ) - N|) ≤
        s.numberWeight n * canonicalFreeEnergy ⟨n, L⟩ v T := by
    by_cases hn : 0 < s.numberWeight n
    · exact mul_le_mul_of_nonneg_left (hSupport n hn) hn.le
    · have hZero : s.numberWeight n = 0 := le_antisymm (not_lt.mp hn) (s.numberWeight_nonneg n)
      simp only [hZero, zero_mul, le_rfl]
  have hLine : HasSum
      (fun n ↦ s.numberWeight n * (base + slope * ((n : ℝ) - N) - error * |(n : ℝ) - N|))
      (base + slope * (s.meanParticles - N) - error * sectorError) := by
    convert (((s.numberWeight_sum.mul_right (base - slope * N)).add
      (s.number_summable.hasSum.mul_left slope)).sub (hError.mul_left error)) using 1
    · funext n
      ring
    · unfold FockSpectralTrial.meanParticles
      ring
  have hMean := hasSum_le hPoint hLine hMixture.1.hasSum
  have hCost := mul_le_mul_of_nonneg_left hNumber.2 T.property.le
  linarith only [hMean, hCost, hMixture.2.2]

end
end BoseEinstein

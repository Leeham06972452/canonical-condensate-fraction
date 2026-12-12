import BoseEinstein.CanonicalHusimiFockLift
import BoseEinstein.FockSelectedHusimiEntropy

/-!
# Exact canonical selected Husimi entropy and the global ideal defect
-/

namespace BoseEinstein

open InformationTheory
open scoped ENNReal

noncomputable section

/-- The physical fixed-number trial obeys the full selected-mode Husimi
entropy bound against the massive ideal dispersion. -/
theorem SectorSpectralTrial.selectedHusimi_klDiv_geometricHusimiProduct_le
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (T : Temperature)
    (S : Finset Mode) (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hG : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hGap : ∀ k, g k ≤ A * momentumNorm b.side k ^ 2 + B) :
    klDiv (s.selectedHusimiMeasure S)
      (geometricHusimiProduct (fun j : S ↦ idealGeometricSuccess (g j) (hg j).le)) ≤
      ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k * occupationGapEnergy g k.counts) -
        s.entropy + idealDispersionLogPartition g) := by
  simpa only [s.asFockTrial_selectedHusimiMeasure, s.asFockTrial_idealEntropyDefect] using
    s.asFockTrial.selectedHusimi_klDiv_geometricHusimiProduct_le T
      s.asFockTrial_weightedSectorEnergy_summable S g hg hG hGap

/-- Canonical specialization of the joint selected-mode entropy bound
to the physical massive upper-band reference. -/
theorem SectorSpectralTrial.selectedHusimi_klDiv_upperIdealHusimi_le
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (T : Temperature)
    {β m r R : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    klDiv (s.selectedHusimiMeasure (thermalAnnulusModes b.side r R))
      (upperIdealHusimi b.side β m r R hβ.le hm.le) ≤
      ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k *
        occupationGapEnergy (idealModeGap b.side β m) k.counts) -
        s.entropy + idealDispersionLogPartition (idealModeGap b.side β m)) := by
  simpa only [s.asFockTrial_selectedHusimiMeasure, s.asFockTrial_idealEntropyDefect] using
    s.asFockTrial.selectedHusimi_klDiv_upperIdealHusimi_le T s.asFockTrial_weightedSectorEnergy_summable
      (r := r) (R := R) hβ hm

end
end BoseEinstein

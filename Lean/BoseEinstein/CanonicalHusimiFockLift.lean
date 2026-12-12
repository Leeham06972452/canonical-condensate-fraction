import BoseEinstein.FockHusimiSpectralInput

/-!
# Fixed-number canonical states as actual periodic Fock trials
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

variable {b : Box} {v : Interaction}

/-- Embed the canonical spectral state in the number-diagonal Fock trial
with unit probability on its original particle number. -/
def SectorSpectralTrial.asFockTrial (s : SectorSpectralTrial b v) : FockSpectralTrial b.side v where
  numberWeight n := if n = b.particles then 1 else 0
  numberWeight_nonneg n := by split <;> norm_num
  numberWeight_sum := hasSum_ite_eq b.particles (1 : ℝ)
  number_summable := by
    refine (hasSum_ite_eq b.particles (b.particles : ℝ)).summable.congr ?_
    intro n
    by_cases h : n = b.particles <;> simp [h]
  sector n h := by
    have hn : n = b.particles := by by_contra hne; simp [hne] at h
    subst n
    exact s

@[simp] theorem SectorSpectralTrial.asFockTrial_numberWeight
    (s : SectorSpectralTrial b v) (n : ℕ) :
    s.asFockTrial.numberWeight n = if n = b.particles then 1 else 0 := rfl

@[simp] theorem SectorSpectralTrial.asFockTrial_sector
    (s : SectorSpectralTrial b v) (h : 0 < s.asFockTrial.numberWeight b.particles) :
    s.asFockTrial.sector b.particles h = s := rfl

private theorem SectorSpectralTrial.asFockTrial_weightedSectorEnergy_eq
    (s : SectorSpectralTrial b v) (n : ℕ) :
    s.asFockTrial.weightedSectorEnergy n = if n = b.particles then s.energy else 0 := by
  by_cases h : n = b.particles
  · subst n
    simp [FockSpectralTrial.weightedSectorEnergy]
  · simp [FockSpectralTrial.weightedSectorEnergy, h]

theorem SectorSpectralTrial.asFockTrial_weightedSectorEnergy_summable
    (s : SectorSpectralTrial b v) : Summable s.asFockTrial.weightedSectorEnergy :=
  (hasSum_ite_eq b.particles s.energy).summable.congr (fun n ↦ (s.asFockTrial_weightedSectorEnergy_eq n).symm)

@[simp] theorem SectorSpectralTrial.asFockTrial_entropy (s : SectorSpectralTrial b v) :
    s.asFockTrial.entropy = s.entropy := by
  have hN (n : ℕ) : Real.negMulLog (s.asFockTrial.numberWeight n) = 0 := by
    by_cases h : n = b.particles <;> simp [h, Real.negMulLog]
  have hE (n : ℕ) : s.asFockTrial.weightedSectorEntropy n = if n = b.particles then s.entropy else 0 := by
    by_cases h : n = b.particles
    · subst n
      simp [FockSpectralTrial.weightedSectorEntropy]
    · simp [FockSpectralTrial.weightedSectorEntropy, h]
  simp only [FockSpectralTrial.entropy, hN, hE, tsum_zero, tsum_ite_eq, zero_add]

@[simp] theorem SectorSpectralTrial.asFockTrial_selectedHusimiMeasure
    (s : SectorSpectralTrial b v) (S : Finset Mode) :
    s.asFockTrial.selectedHusimiMeasure S = s.selectedHusimiMeasure S := by
  ext Q hQ
  rw [FockSpectralTrial.selectedHusimiMeasure, Measure.sum_apply _ hQ, tsum_eq_single b.particles]
  · simp
  · exact fun n hn ↦ by simp [hn]

@[simp] theorem SectorSpectralTrial.asFockTrial_selectedHusimiSplitMeasure
    (s : SectorSpectralTrial b v) (S T : Finset Mode) :
    s.asFockTrial.selectedHusimiSplitMeasure S T = s.selectedHusimiSplitMeasure S T := by
  rw [FockSpectralTrial.selectedHusimiSplitMeasure, s.asFockTrial_selectedHusimiMeasure]
  rfl

theorem SectorSpectralTrial.asFockTrial_sector_stationary
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    (n : ℕ) (hn : 0 < s.asFockTrial.numberWeight n) :
    (s.asFockTrial.sector n hn).selectedHusimiWaveStationary := by
  have h : n = b.particles := by
    by_contra h
    simp [h] at hn
  subst n
  simpa only [s.asFockTrial_sector] using hs

private theorem SectorSpectralTrial.asFockTrial_modeProbability (s : SectorSpectralTrial b v)
    (k : GrandOccupation) :
    s.asFockTrial.modeProbability k =
      if h : k.1 = b.particles then s.modeProbability (h ▸ k.2) else 0 := by
  rcases k with ⟨n, k⟩
  by_cases h : n = b.particles
  · subst n
    simp [FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability]
  · simp [FockSpectralTrial.modeProbability, h]

@[simp] theorem SectorSpectralTrial.asFockTrial_idealEntropyDefect (s : SectorSpectralTrial b v) (g : Mode → ℝ) :
    s.asFockTrial.idealEntropyDefect g =
      (∑' k : Occupation b.particles, s.modeProbability k * occupationGapEnergy g k.counts) -
        s.entropy + idealDispersionLogPartition g := by
  classical
  let i (k : Occupation b.particles) : GrandOccupation := ⟨b.particles, k⟩
  have hi : Function.Injective i := fun _ _ h ↦ by simpa only [i, Sigma.mk.injEq, heq_eq_eq,
    true_and] using h
  let F (k : GrandOccupation) := s.asFockTrial.modeProbability k * occupationGapEnergy g k.2.counts
  have hSupp : Function.support F ⊆ range i := by
    rintro ⟨n, k⟩ hk
    have h : n = b.particles := by
      by_contra hn
      exact hk (by simp [F, s.asFockTrial_modeProbability, hn])
    subst n
    exact ⟨k, rfl⟩
  have h : (∑' k, F k) =
      ∑' k : Occupation b.particles, s.modeProbability k * occupationGapEnergy g k.counts := by
    rw [← hi.tsum_eq hSupp]
    exact tsum_congr (fun k ↦ by simp [F, i, s.asFockTrial_modeProbability])
  unfold FockSpectralTrial.idealEntropyDefect
  rw [s.asFockTrial_entropy]
  exact congrArg (fun x : ℝ ↦ x - s.entropy + idealDispersionLogPartition g) h

end
end BoseEinstein

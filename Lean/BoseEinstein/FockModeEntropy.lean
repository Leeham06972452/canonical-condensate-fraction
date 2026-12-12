import BoseEinstein.FockModeMeasurement

/-!
# Ideal entropy comparison for number-diagonal physical Fock trials
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

/-- Entropy of the spectral weights, including number fluctuations. -/
def FockSpectralTrial.entropy {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) : ℝ :=
  (∑' n, Real.negMulLog (s.numberWeight n)) + ∑' n, s.weightedSectorEntropy n

set_option maxHeartbeats 900000 in
private theorem sectorModeEntropy_summable_of_gap {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hGₛ : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hG : ∀ k, g k ≤ A * momentumNorm b.side k ^ 2 + B) :
    Summable (fun k ↦ Real.negMulLog (s.modeProbability k)) := by
  have hK := s.modeMeanKinetic_le_energy.1
  have hN := s.modeProbability_hasSum.summable
  have hE : Summable (fun k : Occupation b.particles ↦ s.modeProbability k * occupationGapEnergy g k.counts) :=
    ((hK.mul_left A).add (hN.mul_left (B * b.particles))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (s.modeProbability_nonneg k) (occupationGapEnergy_nonneg (fun i ↦ (hg i).le) k.counts))
      (fun k ↦ (mul_le_mul_of_nonneg_left (occupationGapEnergy_le_affine_kinetic b.side k hG)
        (s.modeProbability_nonneg k)).trans_eq (by ring))
  have hI : Function.Injective (fun k : Occupation b.particles ↦ k.counts) := by
    intro x y h
    cases x
    cases y
    simp_all
  exact (idealDispersion_entropy_le_energy_add_logPartition (I := Occupation b.particles) g hg hGₛ
    (fun k : Occupation b.particles ↦ k.counts) hI s.modeProbability
    s.modeProbability_nonneg s.modeProbability_hasSum hE.hasSum).1

set_option maxHeartbeats 2600000 in
/-- The joint plane-wave measurement has at least the entropy of the
number-diagonal Fock spectral state. -/
theorem FockSpectralTrial.entropy_le_modeEntropy {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hGₛ : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hG : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    Summable (fun k ↦ Real.negMulLog (s.modeProbability k)) ∧
      s.entropy ≤ ∑' k, Real.negMulLog (s.modeProbability k) := by
  let p := s.numberWeight
  let q := s.conditionalModeProbability
  have hModeE := s.modeGapEnergy_summable hE (fun k ↦ (hg k).le) hG
  have hModeS : Summable (fun k : GrandOccupation ↦ Real.negMulLog (s.modeProbability k)) :=
    (idealDispersion_entropy_le_energy_add_logPartition (I := GrandOccupation) g hg hGₛ
    (fun k : GrandOccupation ↦ k.2.counts)
    grandOccupation_counts_injective s.modeProbability s.modeProbability_nonneg s.modeProbability_hasSum
    hModeE.hasSum).1
  have hNumberS := (particleNumber_entropy_le_log_mean s.numberWeight_nonneg s.numberWeight_sum
    s.number_summable.hasSum).1
  have hSectS := (s.canonicalMixture_freeEnergy_le T hE).2.1
  have hpS (n : ℕ) : 0 ≤ Real.negMulLog (p n) := Real.negMulLog_nonneg (s.numberWeight_nonneg n)
    (le_hasSum s.numberWeight_sum n (fun j _ ↦ s.numberWeight_nonneg j))
  have hM₀ (k : GrandOccupation) : 0 ≤ Real.negMulLog (s.modeProbability k) :=
    Real.negMulLog_nonneg (s.modeProbability_nonneg k)
      (le_hasSum s.modeProbability_hasSum k (fun j _ ↦ s.modeProbability_nonneg j))
  have hs₀ (n : ℕ) : 0 ≤ s.weightedSectorEntropy n := by
    by_cases hn : 0 < s.numberWeight n
    · have hLoc : 0 ≤ (s.sector n hn).entropy := tsum_nonneg (fun i ↦
        Real.negMulLog_nonneg ((s.sector n hn).weight_nonneg i)
          (le_hasSum (s.sector n hn).weight_sum i (fun j _ ↦ (s.sector n hn).weight_nonneg j)))
      exact show 0 ≤ s.weightedSectorEntropy n from by
        rw [FockSpectralTrial.weightedSectorEntropy, dite_eq_left hn]
        exact mul_nonneg hn.le hLoc
    · simp only [FockSpectralTrial.weightedSectorEntropy, dite_eq_right hn, le_rfl]
  have hEntRow (n : ℕ) :
      ENNReal.ofReal (s.weightedSectorEntropy n) ≤ ENNReal.ofReal (p n) * spectralShannonEntropy (q n) := by
    by_cases hn : 0 < s.numberWeight n
    · let r := s.sector n hn
      have hRowS := sectorModeEntropy_summable_of_gap r g hg hGₛ hG
      have hPhysS := (r.canonicalFreeEnergy_le T).2.1
      have hLoc := spectralShannonEntropy_le_basisWeights (occupationBasis ⟨n, L⟩)
        (formEmbedding ⟨n, L⟩ v ∘ r.state) r.orthonormal_state r.weight r.weight_nonneg r.weight_sum hPhysS hRowS
      have hLoc' : ENNReal.ofReal r.entropy ≤ spectralShannonEntropy (q n) := by
        unfold SectorSpectralTrial.entropy
        rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦
          Real.negMulLog_nonneg (r.weight_nonneg i) (le_hasSum r.weight_sum i (fun j _ ↦ r.weight_nonneg j))) hPhysS]
        change spectralShannonEntropy r.weight ≤ _
        have hEq : q n = r.modeProbability := funext (fun k ↦ by
          simp only [q, r, FockSpectralTrial.conditionalModeProbability, dite_eq_left hn])
        rw [hEq]
        exact hLoc
      rw [FockSpectralTrial.weightedSectorEntropy, dite_eq_left hn, ENNReal.ofReal_mul hn.le]
      exact mul_le_mul_of_nonneg_left hLoc' zero_le
    · rw [FockSpectralTrial.weightedSectorEntropy, dite_eq_right hn, ENNReal.ofReal_zero]
      exact zero_le
  have hSplit := spectralShannonEntropy_number_sectors p q s.numberWeight_nonneg s.numberWeight_sum
    s.conditionalModeProbability_nonneg s.conditionalModeProbability_hasSum
  have hModeEq : ENNReal.ofReal (∑' k, Real.negMulLog (s.modeProbability k)) =
      spectralShannonEntropy p + ∑' n, ENNReal.ofReal (p n) * spectralShannonEntropy (q n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hM₀ hModeS]
    exact hSplit
  refine ⟨hModeS, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hM₀)).1 ?_⟩
  rw [FockSpectralTrial.entropy, ENNReal.ofReal_add (tsum_nonneg hpS) (tsum_nonneg hs₀),
    ENNReal.ofReal_tsum_of_nonneg hpS hNumberS, ENNReal.ofReal_tsum_of_nonneg hs₀ hSectS, hModeEq]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum hEntRow)

/-- The nonnegative ideal entropy defect of a physical number-diagonal
Fock trial for a prescribed dispersion. -/
def FockSpectralTrial.idealEntropyDefect {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (g : Mode → ℝ) : ℝ :=
  (∑' k, s.modeProbability k * occupationGapEnergy g k.2.counts) - s.entropy + idealDispersionLogPartition g

set_option maxHeartbeats 1100000 in
/-- Physical spectral entropy can be used in the measured occupation
inequality for a kinetic-energy reduction. -/
theorem FockSpectralTrial.expectedRemovedGap_le_defect {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (g δ : Mode → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hGap : ∀ k, 0 < g k - δ k) (hSum : Summable (fun k ↦ Real.exp (-(g k - δ k))))
    {A B : ℝ} (hG : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    Summable (fun k ↦ s.modeProbability k * occupationGapEnergy δ k.2.counts) ∧
      (∑' k, s.modeProbability k * occupationGapEnergy δ k.2.counts) ≤
        s.idealEntropyDefect g +
          (idealDispersionLogPartition (fun k ↦ g k - δ k) - idealDispersionLogPartition g) := by
  have hG₀ (k : Mode) : 0 < g k := by linarith only [hGap k, hδ k]
  have hSum' : Summable (fun k ↦ Real.exp (-g k)) := hSum.of_nonneg_of_le
    (fun _ ↦ Real.exp_nonneg _) (fun k ↦ Real.exp_le_exp.2 (by linarith only [hδ k]))
  exact idealDispersion_expectedRemovedGap_le (I := GrandOccupation) g δ hδ hGap hSum (fun k : GrandOccupation ↦ k.2.counts)
    grandOccupation_counts_injective s.modeProbability s.modeProbability_nonneg s.modeProbability_hasSum
    (s.modeGapEnergy_summable hE (fun k ↦ (hG₀ k).le) hG)
    (s.entropy_le_modeEntropy T hE g hG₀ hSum' hG).2

end
end BoseEinstein

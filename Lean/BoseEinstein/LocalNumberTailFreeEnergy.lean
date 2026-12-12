import BoseEinstein.LocalNumberTailDiluteFock
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy

/-!
# The free-energy premise for the local Fock number-tail bound
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- The measured kinetic expectation and the mean physical pair energy are the
two terms in the spectral mean of the full sector Hamiltonian. -/
theorem SectorSpectralTrial.modeMeanKinetic_add_pairEnergyMean_eq_energy {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) :
    (∑' k, s.modeProbability k * occupationKineticEnergy b.side k) + s.pairEnergyMean = s.energy := by
  let K (i : s.Index) := ∑ p : Direction b, ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2
  let U (i : s.Index) := ∫ X, v.pairEnergy b X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have hKS : Summable (fun i ↦ s.weight i * K i) := s.energy_summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
    (fun i ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))) (s.weight_nonneg i))
  have hMode := hasSum_spectralBasisWeights_observable (occupationBasis b) (formEmbedding b v ∘ s.state)
    s.orthonormal_state.norm_eq_one s.weight s.weight_nonneg s.weight_sum (occupationKineticEnergy b.side)
    (occupationKineticEnergy_nonneg b.side) (fun i ↦ formEmbedding_kinetic_hasSum b v (s.state i)) hKS.hasSum
  change HasSum (fun k ↦ s.modeProbability k * occupationKineticEnergy b.side k) _ at hMode
  rw [hMode.tsum_eq, ← (hKS.hasSum.add s.pairEnergyMean_hasSum.1).tsum_eq]
  unfold SectorSpectralTrial.energy
  refine tsum_congr (fun i ↦ ?_)
  change s.weight i * K i + s.weight i * U i =
    s.weight i * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)
  simp only [K, U, quadraticEnergy, formEmbedding_val, mul_add]

/-- Returning the measured kinetic mean to the full Fock mean leaves the actual pair energy,
with the same prefactor as in the rescaled free energy. -/
theorem FockSpectralTrial.rescaledEnergyAboveKinetic_eq_pairEnergyMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hE : Summable s.weightedSectorEnergy) :
    s.rescaledEnergyAboveKinetic = rescaledKineticCoefficient * s.pairEnergyMean := by
  let f (k : GrandOccupation) := s.modeProbability k * occupationKineticEnergy L k.2
  let K (n : ℕ) := ∑' k : Occupation n, f ⟨n, k⟩
  let U := s.weightedSectorObservable (fun _ t ↦ t.pairEnergyMean)
  have hf : Summable f := s.modeMeanKinetic_summable hE
  have hUS := s.pairEnergyMean_hasSum hE
  have hU₀ (n : ℕ) : 0 ≤ U n :=
    s.weightedSectorObservable_nonneg (fun n hn ↦ (s.sector n hn).pairEnergyMean_hasSum.2.1) n
  have hRow (n : ℕ) : K n + U n = s.weightedSectorEnergy n := by
    by_cases hn : 0 < s.numberWeight n
    · simp only [K, U, f, FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability,
        FockSpectralTrial.weightedSectorObservable, FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn,
        mul_assoc, tsum_mul_left, ← mul_add, (s.sector n hn).modeMeanKinetic_add_pairEnergyMean_eq_energy]
    · have hz : s.numberWeight n = 0 := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
      simp [K, U, f, FockSpectralTrial.modeProbability, FockSpectralTrial.weightedSectorObservable,
        FockSpectralTrial.weightedSectorEnergy, hz]
  have hKS : Summable K := hE.of_nonneg_of_le
    (fun n ↦ tsum_nonneg (fun k ↦ mul_nonneg (s.modeProbability_nonneg _) (occupationKineticEnergy_nonneg _ _)))
    (fun n ↦ (le_add_of_nonneg_right (hU₀ n)).trans_eq (hRow n))
  have hEnergy : (∑' k, f k) + s.pairEnergyMean = ∑' n, s.weightedSectorEnergy n := by
    rw [hf.tsum_sigma' (fun n ↦ hf.sigma_factor n), ← hUS.tsum_eq, ← hKS.tsum_add hUS.summable]
    exact tsum_congr hRow
  change rescaledKineticCoefficient * ((∑' n, s.weightedSectorEnergy n) - ∑' k, f k) = _
  rw [← hEnergy, add_sub_cancel_left]

end
end BoseEinstein

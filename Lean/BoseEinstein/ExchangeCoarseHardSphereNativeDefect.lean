import BoseEinstein.ExchangeCoarseLocalEnergy
import BoseEinstein.LocalNumberTailFreeEnergy
import BoseEinstein.SparseFieldWeightedSector

/-! The native rough exchange yields the hard-sphere auxiliary reference-defect budget. -/

namespace BoseEinstein
open MeasureTheory Set
open OAI.HardSphere

noncomputable section

private theorem FockSpectralTrial.hardSphere_rescaledEnergyAboveKinetic_eq_zero
    {H a : SideLength} (U : FockSpectralTrial H (.hardSphere a)) (hU : Summable U.weightedSectorEnergy) :
    U.rescaledEnergyAboveKinetic = 0 := by
  rw [U.rescaledEnergyAboveKinetic_eq_pairEnergyMean hU]
  have hPair : U.pairEnergyMean = 0 := by
    unfold FockSpectralTrial.pairEnergyMean
    have h (n : ℕ) : U.weightedSectorObservable (fun _ sex ↦ sex.pairEnergyMean) n = 0 := by
      unfold FockSpectralTrial.weightedSectorObservable
      split <;> simp [SectorSpectralTrial.pairEnergyMean, Interaction.pairEnergy]
    simp_rw [h, tsum_zero]
  rw [hPair, mul_zero]

theorem nativeExchangeInverseTemperature_readout (T : Temperature) :
    ((T.val⁻¹ / rescaledKineticCoefficient) * rescaledKineticCoefficient)⁻¹ = T.val := by
  rw [div_mul_cancel₀ _ rescaledKineticCoefficient_pos.ne', inv_inv]

set_option maxHeartbeats 1600000 in
/-- The canonical sector excess in the native exchange free-energy units. -/
theorem SectorSpectralTrial.nativeExchange_excess_eq_of_sectorExcess
    (b : Box) (a : SideLength) (T : Temperature) {f : Torus b.side → ℝ} (μ : ℝ)
    (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a))
    (hE : staticFieldSectorExcess b (.hardSphere a) T f 1 μ j =
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
        μ * ((b.particles : ℝ) - j.val)) :
    let β := T.val⁻¹ / rescaledKineticCoefficient
    rescaledKineticCoefficient * U.energy - U.entropy / β - rescaledKineticCoefficient *
      canonicalFreeEnergy b (.hardSphere a) T + (rescaledKineticCoefficient * μ) * ((b.particles : ℝ) - j.val) =
      rescaledKineticCoefficient * staticFieldSectorExcess b (.hardSphere a) T f 1 μ j := by
  intro β
  have hT : β⁻¹ = T.val * rescaledKineticCoefficient := by
    dsimp only [β]
    rw [inv_div, div_inv_eq_mul, mul_comm]
  rw [hE, div_eq_mul_inv, hT]
  ring

set_option maxHeartbeats 2500000 in
/-- If the actual hard-sphere exchange has the rough cost bounds, its auxiliary Fock outputs
have the required summed massive-reference defect. There is no finite pair-energy term in a
hard-sphere output. The input excess is allowed in the original canonical free-energy units. -/
theorem exists_exchangeCoarseHardSphereNativeDefect_le_of_exchangeBalance
    {βstar B S : ℝ} (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {I : Type*} {L H a : SideLength}
      (physicalOut : FockSpectralTrial L (.hardSphere a)) (j : ℕ) (cells : Finset I)
      (auxiliary : I → FockSpectralTrial H (.hardSphere a))
      (wDiscard : I → Interaction) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
      {β u K F N slope μ Fin Ain Nin E localCount neighborhood cost : ℝ},
      ∀ (hβ : 0 < β), βstar ≤ β → 0 < u → u ≤ β → u ≤ 1 → 1 ≤ K → u * K ^ 3 = K →
      H.val = 24 * K → cells.Nonempty → (j : ℝ) ≤ N → slope + u ^ 2 ≤ μ → 0 ≤ E →
      Summable physicalOut.weightedSectorEnergy →
      (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) →
      (∀ i ∈ cells, Summable (discarded i).weightedSectorEnergy) →
      (∑' n, physicalOut.numberWeight n * |(n : ℝ) - j|) ≤ localCount →
      (∀ n, 0 < physicalOut.numberWeight n → F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ (.hardSphere a)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      Fin - F + μ * (N - j) ≤ rescaledKineticCoefficient * E →
      Ain + u * Nin = -(cells.card : ℝ) * (massiveIdealLogPartition H β u / β) →
      physicalOut.meanParticles + (∑ i ∈ cells, (auxiliary i).meanParticles) +
        (∑ i ∈ cells, (discarded i).meanParticles) = j + Nin →
      physicalOut.rescaledFreeEnergy hβ + (∑ i ∈ cells, (auxiliary i).rescaledFreeEnergy hβ) +
        (∑ i ∈ cells, (discarded i).rescaledFreeEnergy hβ) ≤ Fin + Ain + cost →
      0 ≤ localCount → 0 ≤ neighborhood → 0 ≤ (∑ i ∈ cells, (discarded i).meanParticles) →
      |slope| ≤ S * u → localCount ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      |(∑ i ∈ cells, (auxiliary i).meanParticles) - Nin| ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      cost ≤ B * u * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (discarded i).meanParticles) ≤ B * u ^ 3 * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect β u) ≤
        D * (E + (cells.card : ℝ) * K + u * neighborhood) := by
  obtain ⟨D, hD, hRough⟩ := exchangeCoarse_rough_le_of_localCosts hβstar hB hS
  refine ⟨D, hD, ?_⟩
  intro I L H a physicalOut j cells auxiliary wDiscard discarded β u K F N slope μ Fin Ain Nin E
    localCount neighborhood cost hβ hβstar' hu huβ hu₁ hK hScale hH hCells hj hμ hE hEnergy hAux hDiscard
    hLocal hSupport hExcess hInput hNumber hBalance hL₀ hn hDiscard₀ hSlope hLocal' hChange hCost hScreen
  have hk : rescaledKineticCoefficient ≤ 1 := by
    unfold rescaledKineticCoefficient
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hE' : Fin - F + μ * (N - j) ≤ E := hExcess.trans (mul_le_of_le_one_left hE hk)
  have hAuxK : (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) =
      ∑ i ∈ cells, (auxiliary i).rescaledFreeEnergy hβ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(auxiliary i).hardSphere_rescaledEnergyAboveKinetic_eq_zero (hAux i hi), sub_zero]
  have hBalance' : physicalOut.rescaledFreeEnergy hβ +
      (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) +
      (∑ i ∈ cells, (discarded i).rescaledFreeEnergy hβ) + 0 ≤ Fin + Ain + cost := by
    rwa [hAuxK, add_zero]
  have h := physicalOut.exchangeCoarse_massiveDefect_add_saved_le j cells auxiliary wDiscard discarded hβ hu huβ hj hμ
    hEnergy hAux hDiscard hLocal hSupport hE' hInput hNumber hBalance'
  rw [add_zero] at h
  exact h.trans (hRough cells H hCells hH hβstar' hu hu₁ hK hScale hE hL₀ hn hDiscard₀ hSlope
    hLocal' hChange hCost hScreen)

end
end BoseEinstein

import BoseEinstein.ExchangeCoarseHardSphereNativeDefect

/-! The rough hard-sphere exchange with auxiliary energy evaluated against the ideal reference. -/
namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere

noncomputable section

set_option maxHeartbeats 2500000 in
/-- The native exchange balance with ideal auxiliary energy pays for the sum of massive-reference
defects and comparison pair energy on the plateaus. The original canonical input excess is
converted to the rescaled energy units. -/
theorem exists_exchangeCoarseHardSphereComparisonDefect_le_of_exchangeBalance
    {βstar B S : ℝ} (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {I : Type*} {L H a : SideLength} {w : Interaction}
      (physicalOut : FockSpectralTrial L (.hardSphere a)) (j : ℕ) (cells : Finset I)
      (auxiliary : I → FockSpectralTrial H w)
      (plateauPair : I → ℝ)
      (wDiscard : I → Interaction) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
      {β u K F N slope μ Fin Ain Nin E localCount neighborhood cost saved : ℝ},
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
      physicalOut.rescaledFreeEnergy hβ +
        (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) +
        (∑ i ∈ cells, (discarded i).rescaledFreeEnergy hβ) + saved ≤ Fin + Ain + cost →
      (∑ i ∈ cells, plateauPair i) ≤ saved →
      0 ≤ localCount → 0 ≤ neighborhood → 0 ≤ (∑ i ∈ cells, (discarded i).meanParticles) →
      |slope| ≤ S * u → localCount ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      |(∑ i ∈ cells, (auxiliary i).meanParticles) - Nin| ≤ B * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      cost ≤ B * u * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (discarded i).meanParticles) ≤ B * u ^ 3 * ((cells.card : ℝ) * K ^ 3 + neighborhood) →
      (∑ i ∈ cells, (plateauPair i + (auxiliary i).massiveReferenceDefect β u)) ≤
        D * (E + (cells.card : ℝ) * K + u * neighborhood) := by
  obtain ⟨D, hD, hRough⟩ := exchangeCoarse_rough_le_of_localCosts hβstar hB hS
  refine ⟨D, hD, ?_⟩
  intro I L H a w physicalOut j cells auxiliary plateauPair wDiscard discarded β u K F N slope μ Fin Ain Nin E
    localCount neighborhood cost saved hβ hβstar' hu huβ hu₁ hK hScale hH hCells hj hμ hE hEnergy hAux hDiscard
    hLocal hSupport hExcess hInput hNumber hBalance hPair hL₀ hn hDiscard₀ hSlope hLocal' hChange hCost hScreen
  have hk : rescaledKineticCoefficient ≤ 1 := by
    unfold rescaledKineticCoefficient
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hE' : Fin - F + μ * (N - j) ≤ E := hExcess.trans (mul_le_of_le_one_left hE hk)
  have h := physicalOut.exchangeCoarse_massiveDefect_add_saved_le j cells auxiliary wDiscard discarded hβ hu huβ hj hμ
    hEnergy hAux hDiscard hLocal hSupport hE' hInput hNumber hBalance
  rw [Finset.sum_add_distrib, add_comm]
  calc
    _ <= (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect β u) + saved := add_le_add le_rfl hPair
    _ <= _ := h.trans (hRough cells H hCells hH hβstar' hu hu₁ hK hScale hE hL₀ hn hDiscard₀ hSlope
      hLocal' hChange hCost hScreen)

end
end BoseEinstein

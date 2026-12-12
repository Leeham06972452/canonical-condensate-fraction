import BoseEinstein.ExchangeFillingIdealGibbsEntropy
import BoseEinstein.ExchangeCoarseIdealDiscardedBalance

/-! The upper native exchange with ideal kinetic free energies in both auxiliary arms. -/
namespace BoseEinstein

open private exchangeFillingRescaledFreeEnergy_eq from BoseEinstein.ExchangeFillingEntropyWave

noncomputable section

/-- Subtracting a bounded comparison interaction gives the kinetic free
energy of a spectral auxiliary or discarded output. -/
theorem FockSpectralTrial.rescaledFreeEnergy_sub_aboveKinetic
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β) :
    s.rescaledFreeEnergy hβ - s.rescaledEnergyAboveKinetic =
      rescaledKineticCoefficient * (∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2) -
        s.entropy / β := by
  rw [exchangeFillingRescaledFreeEnergy_eq]
  unfold FockSpectralTrial.rescaledEnergyAboveKinetic
  field_simp [hβ.ne', rescaledKineticCoefficient_pos.ne']
  ring

/-- From the actual kinetic-plus-physical-pair estimate and the corresponding
entropy balance, the retained and discarded arms are evaluated at their
ideal free energies. -/
theorem exchangeFillingIdealAuxiliaryFreeEnergy_le
    {b : Box} {L M : SideLength} {v vph vaux vdisc : Interaction}
    (input : SectorSpectralTrial b v) (physical : FockSpectralTrial L vph)
    (retained : FockSpectralTrial M vaux) (discarded : FockSpectralTrial M vdisc)
    {β u cost saved : ℝ} (hβ : 0 < β)
    (hEntropy : input.entropy + idealExchangeInputEntropy M β u ≤ physical.entropy + retained.entropy + discarded.entropy)
    (hEnergy : rescaledKineticCoefficient * (∑' n, physical.weightedSectorEnergy n) +
      rescaledKineticCoefficient * (∑' k : GrandOccupation, retained.modeProbability k * occupationKineticEnergy M k.2) +
      rescaledKineticCoefficient * (∑' k : GrandOccupation, discarded.modeProbability k * occupationKineticEnergy M k.2) +
      saved ≤ rescaledKineticCoefficient * input.energy +
        (∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x) + cost) :
    physical.rescaledFreeEnergy hβ +
      (retained.rescaledFreeEnergy hβ - retained.rescaledEnergyAboveKinetic) +
      (discarded.rescaledFreeEnergy hβ - discarded.rescaledEnergyAboveKinetic) + saved ≤
      (rescaledKineticCoefficient * input.energy - input.entropy / β) +
        idealExchangeInputFreeEnergy M β u + cost := by
  rw [exchangeFillingRescaledFreeEnergy_eq physical hβ,
    retained.rescaledFreeEnergy_sub_aboveKinetic, discarded.rescaledFreeEnergy_sub_aboveKinetic]
  unfold idealExchangeInputFreeEnergy
  have hCoeff : rescaledKineticCoefficient * (β * rescaledKineticCoefficient)⁻¹ = β⁻¹ := by
    field_simp [hβ.ne', rescaledKineticCoefficient_pos.ne']
  have h := div_le_div_of_nonneg_right hEntropy hβ.le
  rw [mul_sub, ← mul_assoc, hCoeff]
  simp only [div_eq_mul_inv, add_mul] at h ⊢
  linarith only [h, hEnergy]

end
end BoseEinstein

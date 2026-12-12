import BoseEinstein.CanonicalBoundedNeumannKineticMean
import BoseEinstein.CanonicalSelectedHusimiTranslation

/-!
# Canonical Gibbs input to the physical Weyl limit
-/

namespace BoseEinstein

noncomputable section

open private canonicalBoundedSectorTrial_energy_eq from BoseEinstein.CanonicalBoundedNeumannKineticMean

/-- The actual fixed-particle canonical Gibbs spectral mixture for either
repulsive interaction. -/
def canonicalPhysicalSectorTrial (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) : SectorSpectralTrial b v := by
  cases v with
  | hardSphere a => exact canonicalHardSphereSectorTrial b a T hZ
  | bounded w => exact canonicalBoundedSectorTrial b w T

/-- The actual canonical mixture satisfies the wave stationarity required
by the simultaneous physical Husimi replacement. -/
theorem canonicalPhysicalSectorTrial_selectedHusimiWaveStationary (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).selectedHusimiWaveStationary := by
  cases v with
  | hardSphere a => exact canonicalHardSphereSectorTrial_waveCovariance b a T hZ
  | bounded w => exact canonicalBoundedSectorTrial_waveCovariance b w T

/-- The mean spectral energy of the actual physical trial is the
canonical Gibbs mean used in the two-temperature free-energy estimate. -/
theorem canonicalPhysicalSectorTrial_energy (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).energy = canonicalMeanEnergy b v T := by
  cases v with
  | hardSphere a =>
    change (canonicalHardSphereSectorTrial b a T hZ).energy = _
    change (∑' i : HardSphereEigenIndex b a, gibbsEnergyWeight (hardSphereEigenenergy b a) T i *
      quadraticEnergy b (.hardSphere a) (hardSphereEigenJet b a i)) = _
    simp only [quadraticEnergy_hardSphereEigenJet, canonicalMeanEnergy, spectralCanonicalMeanEnergy]
    exact tsum_congr fun i ↦ mul_comm _ _
  | bounded w => exact canonicalBoundedSectorTrial_energy_eq b w T

/-- Bulk free-energy control supplies precisely the physical Weyl
high-frequency energy-density bound in both canonical models. -/
theorem canonicalPhysicalSectorTrial_energy_density_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {C : ℝ}
    (hF : (2 * canonicalFreeEnergy b v T - canonicalFreeEnergy b v (doubleTemperature T)) / b.volume ≤ C) :
    (canonicalPhysicalSectorTrial b v T hZ).energy / b.side.val ^ 3 ≤ C := by
  rw [canonicalPhysicalSectorTrial_energy]
  exact (div_le_div_of_nonneg_right (canonicalMeanEnergy_le_doubleFreeEnergy b v T hZ) b.volume_pos.le).trans hF

end
end BoseEinstein


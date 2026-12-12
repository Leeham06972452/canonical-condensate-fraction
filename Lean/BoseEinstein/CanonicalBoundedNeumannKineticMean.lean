import BoseEinstein.CanonicalBoundedTranslationCovariance
import BoseEinstein.CanonicalHardSphereNeumannKineticMean

/-! # Local kinetic energy density of the physical bounded-repulsion Gibbs state -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal
open private SectorSpectralTrial.kineticDirection_summable from BoseEinstein.LocalStateTranslation
open private canonicalBoundedForm_jet from BoseEinstein.CanonicalBoundedTranslationCovariance
open private torusVolume_localHalfOpenCube from BoseEinstein.CanonicalHardSphereNeumannKineticMean

noncomputable section

variable (b : Box) (v : BoundedRepulsion) (T : Temperature)

set_option maxHeartbeats 500000 in
private theorem canonicalBoundedSectorTrial_localKineticMean_eq (o : Fin 3 → ℝ) (l : ℝ) :
    (canonicalBoundedSectorTrial b v T).localKineticMean (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l) =
      canonicalTerminalNeumannKineticMean b (.bounded v) T o l := by
  let s := canonicalBoundedSectorTrial b v T
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  let R (p : Direction b) (i : s.Index) := s.weight i *
    ∫ X in {X : Configuration b | X p.1 ∈ Q}, ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2
  have hS (p : Direction b) : Summable (R p) :=
    summable_weighted_setIntegral_lp_norm_sq s.weight (fun i ↦ (hilbertJetEquiv b (s.state i).val).2 p)
      s.weight_nonneg (SectorSpectralTrial.kineticDirection_summable s p) _
  change (∑ p : Direction b, ∑' i, R p i) = _
  rw [← Summable.tsum_finsetSum (fun p _ ↦ hS p)]
  dsimp only [R, Q, s, canonicalBoundedSectorTrial, canonicalTerminalNeumannKineticMean,
    terminalJetLocalKinetic]
  simp only [← Finset.mul_sum, canonicalBoundedForm_jet]
  rfl

set_option maxHeartbeats 500000 in
private theorem canonicalBoundedSectorTrial_energy_eq :
    (canonicalBoundedSectorTrial b v T).energy = canonicalMeanEnergy b (.bounded v) T := by
  dsimp only [SectorSpectralTrial.energy, canonicalBoundedSectorTrial, canonicalMeanEnergy,
    spectralCanonicalMeanEnergy]
  simp only [canonicalBoundedForm_jet, quadraticEnergy_boundedEigenJet]
  exact tsum_congr fun i ↦ mul_comm _ _

/-- The physical canonical bounded-interaction Gibbs local kinetic budget is
at most the global energy density times the cube volume. -/
theorem canonicalTerminalNeumannKineticMean_bounded_le_meanEnergy
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) :
    canonicalTerminalNeumannKineticMean b (.bounded v) T o l ≤
      (l ^ 3 / b.volume) * canonicalMeanEnergy b (.bounded v) T := by
  let s := canonicalBoundedSectorTrial b v T
  have hs : s.translationInvariantSpatialMeans :=
    s.translationInvariantSpatialMeans_of_waveCovariance (canonicalBoundedSectorTrial_waveCovariance b v T)
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube o l)
  rw [← canonicalBoundedSectorTrial_localKineticMean_eq b v T o l,
    s.localKineticMean_eq hs hQ, torusVolume_localHalfOpenCube b o hl hSub]
  have h := s.localKineticMean_le_energy univ
  change s.localKineticMean univ ≤ (canonicalBoundedSectorTrial b v T).energy at h
  rw [canonicalBoundedSectorTrial_energy_eq b v T] at h
  exact mul_le_mul_of_nonneg_left h (div_nonneg (pow_nonneg hl _) b.volume_pos.le)

/-- The same two-temperature bulk free-energy density bound controls the
kinetic budget in a fixed-width cube for bounded and hard-sphere repulsion. -/
theorem canonicalTerminalNeumannKineticMean_le_of_bulk_freeEnergy (v : Interaction)
    (hZ : 0 < interactionPartitionFunction b v T)
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) {C : ℝ}
    (hF : (2 * canonicalFreeEnergy b v T - canonicalFreeEnergy b v (doubleTemperature T)) / b.volume ≤ C) :
    canonicalTerminalNeumannKineticMean b v T o l ≤ l ^ 3 * C := by
  cases v with
  | bounded v =>
    apply (canonicalTerminalNeumannKineticMean_bounded_le_meanEnergy b v T o hl hSub).trans
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (canonicalMeanEnergy_le_doubleFreeEnergy b (.bounded v) T hZ)
        b.volume_pos.le).trans hF) (pow_nonneg hl _)
  | hardSphere a => exact canonicalTerminalNeumannKineticMean_hardSphere_le b a T hZ o hl hSub hF

end
end BoseEinstein

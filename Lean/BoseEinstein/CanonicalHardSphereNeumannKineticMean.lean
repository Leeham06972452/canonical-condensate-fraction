import BoseEinstein.CanonicalHardSphereTranslationCovariance

/-! # Local kinetic energy density of the physical hard-sphere Gibbs state -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
open private SectorSpectralTrial.kineticDirection_summable from BoseEinstein.LocalStateTranslation

noncomputable section

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
  (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)

private theorem canonicalHardSphereSectorTrial_localKineticMean_eq
    (o : Fin 3 → ℝ) (l : ℝ) :
    (canonicalHardSphereSectorTrial b a T hZ).localKineticMean (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l) =
      canonicalTerminalNeumannKineticMean b (.hardSphere a) T o l := by
  let s := canonicalHardSphereSectorTrial b a T hZ
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  let R (p : Direction b) (i : s.Index) := s.weight i *
    ∫ X in {X : Configuration b | X p.1 ∈ Q}, ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2
  have hS (p : Direction b) : Summable (R p) :=
    summable_weighted_setIntegral_lp_norm_sq s.weight (fun i ↦ (hilbertJetEquiv b (s.state i).val).2 p)
      s.weight_nonneg (SectorSpectralTrial.kineticDirection_summable s p) _
  change (∑ p : Direction b, ∑' i, R p i) = _
  rw [← Summable.tsum_finsetSum (fun p _ ↦ hS p)]
  change (∑' i : HardSphereEigenIndex b a,
    ∑ p : Direction b, gibbsEnergyWeight (hardSphereEigenenergy b a) T i *
      ∫ X in {X | X p.1 ∈ Q}, ‖(hardSphereEigenJet b a i).2 p X‖ ^ 2) = _
  simp only [← Finset.mul_sum, canonicalTerminalNeumannKineticMean, terminalJetLocalKinetic]
  rfl

private theorem canonicalHardSphereSectorTrial_localKineticMean_univ :
    (canonicalHardSphereSectorTrial b a T hZ).localKineticMean univ = canonicalMeanEnergy b (.hardSphere a) T := by
  let s := canonicalHardSphereSectorTrial b a T hZ
  change (∑ p : Direction b, ∑' i, s.weight i * ∫ X in {X : Configuration b | X p.1 ∈ univ},
    ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2) = _
  simp only [mem_univ, ofPred_true, Measure.restrict_univ, integral_lp_norm_sq]
  rw [← Summable.tsum_finsetSum (fun p _ ↦ SectorSpectralTrial.kineticDirection_summable s p)]
  change (∑' i : HardSphereEigenIndex b a, ∑ p : Direction b,
    gibbsEnergyWeight (hardSphereEigenenergy b a) T i * ‖(hardSphereEigenJet b a i).2 p‖ ^ 2) = _
  simp only [← Finset.mul_sum, canonicalMeanEnergy, spectralCanonicalMeanEnergy]
  apply tsum_congr
  intro i
  have h := quadraticEnergy_hardSphereEigenJet b a i
  simp only [quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero] at h
  rw [h, mul_comm]

private theorem torusVolume_localHalfOpenCube (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) :
    (volume : Measure (Torus b.side)).real (localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l) = l ^ 3 := by
  have hQ := measurableSet_localHalfOpenCube o l
  have h := (measurePreserving_localTorusPositionLift b.side).restrict_preimage hQ
  rw [Measure.restrict_restrict_of_subset hSub] at h
  have he := congrArg (fun μ : Measure (Fin 3 → ℝ) ↦ μ univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ, volume_localClosedCube o hl] at he
  rw [measureReal_def, he, ENNReal.toReal_ofReal (pow_nonneg hl _)]

include hZ in
/-- In the stationary physical hard-sphere Gibbs state the exact localized
weak-derivative kinetic mean is the global energy density times the cube volume. -/
theorem canonicalTerminalNeumannKineticMean_hardSphere_eq
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) :
    canonicalTerminalNeumannKineticMean b (.hardSphere a) T o l =
      (l ^ 3 / b.volume) * canonicalMeanEnergy b (.hardSphere a) T := by
  let s := canonicalHardSphereSectorTrial b a T hZ
  have hs : s.translationInvariantSpatialMeans :=
    s.translationInvariantSpatialMeans_of_waveCovariance (canonicalHardSphereSectorTrial_waveCovariance b a T hZ)
  let Q := localTorusPositionLift b.side ⁻¹' localHalfOpenCube o l
  have hQ : MeasurableSet Q := (measurePreserving_localTorusPositionLift b.side).measurable
    (measurableSet_localHalfOpenCube o l)
  rw [← canonicalHardSphereSectorTrial_localKineticMean_eq b a T hZ o l,
    s.localKineticMean_eq hs hQ, canonicalHardSphereSectorTrial_localKineticMean_univ b a T hZ,
    torusVolume_localHalfOpenCube b o hl hSub, Box.volume]

include hZ in
/-- A uniform hard-sphere bulk free-energy density bound supplies a uniform
kinetic budget in a fixed-width cube, without an extensive-volume loss. -/
theorem canonicalTerminalNeumannKineticMean_hardSphere_le
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val) {C : ℝ}
    (hF : (2 * canonicalFreeEnergy b (.hardSphere a) T -
      canonicalFreeEnergy b (.hardSphere a) (doubleTemperature T)) / b.volume ≤ C) :
    canonicalTerminalNeumannKineticMean b (.hardSphere a) T o l ≤ l ^ 3 * C := by
  rw [canonicalTerminalNeumannKineticMean_hardSphere_eq b a T hZ o hl hSub,
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (canonicalMeanEnergy_le_doubleFreeEnergy b (.hardSphere a) T hZ)
      b.volume_pos.le).trans hF) (pow_nonneg hl _)

end
end BoseEinstein

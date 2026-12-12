import BoseEinstein.LocalStateTranslationMeasure
import BoseEinstein.SpectralObservableExpectation

/-!
# Local particle and kinetic means of a translation-invariant Fock trial
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Simultaneously translate each labelled position by the same point. -/
def localStateConfigurationShift (b : Box) (z : Torus b.side) (X : Configuration b) :
    Configuration b := fun j ↦ X j + z

theorem measurable_localStateConfigurationShift (b : Box) (z : Torus b.side) :
    Measurable (localStateConfigurationShift b z) :=
  Measurable.of_eval (fun j ↦ (measurable_pi_apply j).add measurable_const)

theorem localState_torusVolume (L : SideLength) :
    (volume : Measure (Torus L)) univ = ENNReal.ofReal (L.val ^ 3) := by
  have h := configuration_volume_univ (⟨1, L⟩ : Box)
  change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure (Torus L))) univ = _ at h
  rwa [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Box.volume, pow_one] at h

theorem localState_torusVolumeReal (L : SideLength) :
    (volume : Measure (Torus L)).real univ = L.val ^ 3 := by
  rw [measureReal_def, localState_torusVolume, ENNReal.toReal_ofReal (pow_nonneg L.property.le _)]

theorem localState_torusVolume_isAddHaarMeasure (L : SideLength) :
    (volume : Measure (Torus L)).IsAddHaarMeasure := by
  let : (volume : Measure (AddCircle L.val)).IsAddHaarMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.IsAddHaarMeasure.smul AddCircle.haarAddCircle
      (ENNReal.ofReal_pos.2 L.property).ne' ENNReal.ofReal_ne_top
  rw [volume_pi]
  exact Measure.pi.isAddHaarMeasure _

variable {b : Box} {v : Interaction}

/-- The diagonal expectations tested on the wave and on each weak derivative are stationary. -/
def SectorSpectralTrial.translationInvariantSpatialMeans (s : SectorSpectralTrial b v) : Prop :=
  spectralSpatialStationary s.weight (fun i ↦ (formEmbedding b v (s.state i)).val)
      (localStateConfigurationShift b) ∧
    ∀ p : Direction b, spectralSpatialStationary s.weight
      (fun i ↦ (hilbertJetEquiv b (s.state i).val).2 p) (localStateConfigurationShift b)

/-- Translation invariance of the spatial expectations of each occupied particle sector. -/
def FockSpectralTrial.translationInvariantSpatialMeans {L : SideLength}
    (s : FockSpectralTrial L v) : Prop :=
  ∀ n hn, (s.sector n hn).translationInvariantSpatialMeans

private theorem spectralSpatialStationary.torusCoordinate_eq {I : Type*}
    {w : I → ℝ} {ψ : I → ConfigurationL2 b}
    (h : spectralSpatialStationary w ψ (localStateConfigurationShift b))
    (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * ‖ψ i‖ ^ 2))
    (j : Fin b.particles) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∑' i, w i * ∫ X in {X : Configuration b | X j ∈ Q}, ‖ψ i X‖ ^ 2) =
      ((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) * ∑' i, w i * ‖ψ i‖ ^ 2 := by
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  have hPos : 0 < (volume : Measure (Torus b.side)).real univ := by
    rw [localState_torusVolumeReal]
    exact pow_pos b.side.property _
  rw [← localState_torusVolumeReal]
  exact h.tsum_setIntegral_eq hw hs (fun X ↦ X j) (measurable_pi_apply j)
    (measurable_localStateConfigurationShift b) (fun z X ↦ add_comm (X j) z) volume hPos hQ

private theorem SectorSpectralTrial.wave_norm_weighted_hasSum (s : SectorSpectralTrial b v) :
    HasSum (fun i ↦ s.weight i * ‖(formEmbedding b v (s.state i)).val‖ ^ 2) 1 := by
  have h (i : s.Index) : ‖(formEmbedding b v (s.state i)).val‖ = 1 := s.orthonormal_state.norm_eq_one i
  simpa only [h, one_pow, mul_one] using s.weight_sum

/-- A stationary particle sector assigns each coordinate the normalized volume of the cell. -/
theorem SectorSpectralTrial.localCoordinateMass_eq (s : SectorSpectralTrial b v)
    (h : s.translationInvariantSpatialMeans) (j : Fin b.particles)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∑' i, s.weight i * ∫ X in {X : Configuration b | X j ∈ Q},
      ‖(formEmbedding b v (s.state i)).val X‖ ^ 2) =
      (volume : Measure (Torus b.side)).real Q / b.side.val ^ 3 := by
  rw [h.1.torusCoordinate_eq s.weight_nonneg s.wave_norm_weighted_hasSum.summable j hQ,
    s.wave_norm_weighted_hasSum.tsum_eq, mul_one]

private theorem SectorSpectralTrial.kineticDirection_summable (s : SectorSpectralTrial b v)
    (p : Direction b) : Summable (fun i ↦ s.weight i * ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2) := by
  refine s.energy_summable.of_nonneg_of_le (fun i ↦ mul_nonneg (s.weight_nonneg i) (sq_nonneg _)) ?_
  intro i
  apply mul_le_mul_of_nonneg_left _ (s.weight_nonneg i)
  unfold quadraticEnergy
  refine (Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖(hilbertJetEquiv b (s.state i).val).2 q‖)
    (Finset.mem_univ p)).trans (le_add_of_nonneg_right ?_)
  exact integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _))

/-- A weak derivative contributes to a stationary local kinetic mean in proportion to volume. -/
theorem SectorSpectralTrial.localCoordinateKinetic_eq (s : SectorSpectralTrial b v)
    (h : s.translationInvariantSpatialMeans) (p : Direction b)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∑' i, s.weight i * ∫ X in {X : Configuration b | X p.1 ∈ Q},
      ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2) =
      ((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) *
        ∑' i, s.weight i * ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2 :=
  (h.2 p).torusCoordinate_eq s.weight_nonneg (s.kineticDirection_summable p) p.1 hQ

/-- The expected number of labelled coordinates in a cell, mixed over an occupied sector. -/
def SectorSpectralTrial.localParticleMean (s : SectorSpectralTrial b v) (Q : Set (Torus b.side)) : ℝ :=
  ∑ j : Fin b.particles, ∑' i, s.weight i *
    ∫ X in {X : Configuration b | X j ∈ Q}, ‖(formEmbedding b v (s.state i)).val X‖ ^ 2

/-- The local mean kinetic form, restricting each derivative to particles in the cell. -/
def SectorSpectralTrial.localKineticMean (s : SectorSpectralTrial b v) (Q : Set (Torus b.side)) : ℝ :=
  ∑ p : Direction b, ∑' i, s.weight i *
    ∫ X in {X : Configuration b | X p.1 ∈ Q}, ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2

theorem SectorSpectralTrial.localParticleMean_eq (s : SectorSpectralTrial b v)
    (h : s.translationInvariantSpatialMeans) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    s.localParticleMean Q = ((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) * b.particles := by
  simp only [SectorSpectralTrial.localParticleMean, s.localCoordinateMass_eq h _ hQ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem SectorSpectralTrial.localKineticMean_eq (s : SectorSpectralTrial b v)
    (h : s.translationInvariantSpatialMeans) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    s.localKineticMean Q = ((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) *
      s.localKineticMean univ := by
  unfold SectorSpectralTrial.localKineticMean
  have hFull (p : Direction b) : (∑' i, s.weight i * ∫ X in {X : Configuration b | X p.1 ∈ univ},
      ‖(hilbertJetEquiv b (s.state i).val).2 p X‖ ^ 2) =
      ∑' i, s.weight i * ‖(hilbertJetEquiv b (s.state i).val).2 p‖ ^ 2 := by
    simp only [mem_univ, ofPred_true, Measure.restrict_univ, integral_lp_norm_sq]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ ↦ (s.localCoordinateKinetic_eq h p hQ).trans (by rw [hFull]))

theorem SectorSpectralTrial.localKineticMean_nonneg (s : SectorSpectralTrial b v)
    (Q : Set (Torus b.side)) : 0 ≤ s.localKineticMean Q :=
  Finset.sum_nonneg (fun _ _ ↦ tsum_nonneg (fun i ↦ mul_nonneg (s.weight_nonneg i)
    (integral_nonneg fun _ ↦ sq_nonneg _)))

theorem SectorSpectralTrial.localKineticMean_le_energy (s : SectorSpectralTrial b v)
    (Q : Set (Torus b.side)) : s.localKineticMean Q ≤ s.energy := by
  let ψ (p : Direction b) (i : s.Index) := (hilbertJetEquiv b (s.state i).val).2 p
  let A (p : Direction b) := {X : Configuration b | X p.1 ∈ Q}
  have hSum (p : Direction b) := s.kineticDirection_summable p
  calc
    _ ≤ ∑ p : Direction b, ∑' i, s.weight i * ‖ψ p i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      have hR := summable_weighted_setIntegral_lp_norm_sq s.weight (ψ p) s.weight_nonneg (hSum p) (A p)
      refine hR.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left ?_ (s.weight_nonneg i)) (hSum p)
      rw [← integral_lp_norm_sq]
      exact setIntegral_le_integral ((Lp.memLp (ψ p i)).integrable_norm_pow (by norm_num))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ = ∑' i, s.weight i * ∑ p : Direction b, ‖ψ p i‖ ^ 2 := by
      simp only [Finset.mul_sum]
      exact (Summable.tsum_finsetSum (fun p _ ↦ hSum p)).symm
    _ ≤ _ := by
      have hKin : Summable (fun i ↦ s.weight i * ∑ p : Direction b, ‖ψ p i‖ ^ 2) := by
        simp only [Finset.mul_sum]
        exact summable_sum (fun p _ ↦ hSum p)
      refine hKin.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left ?_ (s.weight_nonneg i)) s.energy_summable
      exact le_add_of_nonneg_right (integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))

/-- The sector-mixed mean number of particles in a cell. -/
def FockSpectralTrial.localParticleMean {L : SideLength} (s : FockSpectralTrial L v)
    (Q : Set (Torus L)) : ℝ := ∑' n, s.weightedSectorObservable (fun _ t ↦ t.localParticleMean Q) n

/-- The sector-mixed mean of the kinetic form restricted to the cell. -/
def FockSpectralTrial.localKineticMean {L : SideLength} (s : FockSpectralTrial L v)
    (Q : Set (Torus L)) : ℝ := ∑' n, s.weightedSectorObservable (fun _ t ↦ t.localKineticMean Q) n

theorem FockSpectralTrial.localKineticMean_hasSum {L : SideLength} (s : FockSpectralTrial L v)
    (hE : Summable s.weightedSectorEnergy) (Q : Set (Torus L)) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.localKineticMean Q)) (s.localKineticMean Q) :=
  (s.weightedSectorObservable_summable_of_le hE s.weightedSectorEnergy_nonneg
    (fun n hn ↦ (s.sector n hn).localKineticMean_nonneg Q) (fun n hn ↦ by
      rw [FockSpectralTrial.weightedSectorEnergy, dite_eq_left hn]
      exact mul_le_mul_of_nonneg_left ((s.sector n hn).localKineticMean_le_energy Q) hn.le)).hasSum

theorem FockSpectralTrial.localParticleMean_eq {L : SideLength} (s : FockSpectralTrial L v)
    (h : s.translationInvariantSpatialMeans) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    s.localParticleMean Q = ((volume : Measure (Torus L)).real Q / L.val ^ 3) * s.meanParticles := by
  rw [FockSpectralTrial.localParticleMean, FockSpectralTrial.meanParticles, ← tsum_mul_left]
  refine tsum_congr (fun n ↦ ?_)
  by_cases hn : 0 < s.numberWeight n
  · rw [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn,
      (s.sector n hn).localParticleMean_eq (h n hn) hQ]
    exact mul_left_comm _ _ _
  · have hz := le_antisymm (not_lt.1 hn) (s.numberWeight_nonneg n)
    simp [FockSpectralTrial.weightedSectorObservable, hz]

theorem FockSpectralTrial.localKineticMean_eq {L : SideLength} (s : FockSpectralTrial L v)
    (h : s.translationInvariantSpatialMeans) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    s.localKineticMean Q = ((volume : Measure (Torus L)).real Q / L.val ^ 3) * s.localKineticMean univ := by
  simp only [FockSpectralTrial.localKineticMean, ← tsum_mul_left]
  refine tsum_congr (fun n ↦ ?_)
  by_cases hn : 0 < s.numberWeight n
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn,
      (s.sector n hn).localKineticMean_eq (h n hn) hQ]
    exact mul_left_comm _ _ _
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_right hn, mul_zero]

end
end BoseEinstein

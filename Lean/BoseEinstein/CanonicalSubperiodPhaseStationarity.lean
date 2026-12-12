import BoseEinstein.CanonicalSubperiodPhysicalCloseTail
import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.SparseFieldTimeCut

/-! # A common position-cut law for the three active subperiod tests -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

noncomputable section

/-- Time stationarity of the physical half-path configuration follows by
taking the zero field in the static-field stationarity identity. -/
theorem map_canonicalHalfPathMeasure_phase_eq_cutLaw (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (u : Time) :
    (canonicalHalfPathMeasure b v T).map (fun ω ↦ ω u) = canonicalCutLaw b v T := by
  have := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hZero : canonicalStaticFieldTiltedLaw b v T (fun _ ↦ 0) 0 = canonicalLoopMeasure b v T := by
    simp [canonicalStaticFieldTiltedLaw, staticFieldTiltedLaw, staticFieldPartitionRatio]
  have h := map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T
    (f := fun _ ↦ 0) measurable_const (C := 0) (fun _ ↦ by simp) hZ 0 false u
  rw [hZero] at h
  rw [← (measurePreserving_canonicalLoopHalfPath b v T false).map_eq,
    Measure.map_map (continuous_eval_const u).measurable (measurable_canonicalLoopHalfPath b T false)]
  exact h

/-- On the normalized lifted law every measurable symmetric test of one
active configuration has the same probability as at the canonical cut. -/
theorem measure_canonicalSubperiodLiftedMeasure_phaseConfiguration_eq_cutLaw (b : Box) (v : Interaction)
    (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (phase : Fin 3) (U : Set (Configuration b))
    (hU : MeasurableSet U)
    (hRel : ∀ π : Equiv.Perm (Fin b.particles), ∀ x, relabelConfiguration b π x ∈ U ↔ x ∈ U) :
    canonicalSubperiodLiftedMeasure b v T l hr (canonicalSubperiodPhaseConfiguration b phase ⁻¹' U) =
      canonicalCutLaw b v T U := by
  rw [measure_canonicalSubperiodLiftedMeasure_phaseConfiguration b v T hl hr ht phase U hU hRel,
    ← Measure.map_apply (continuous_eval_const _).measurable hU,
    map_canonicalHalfPathMeasure_phase_eq_cutLaw b v T hZ]

/-- All three actual close tests can use a single position-cut estimate.
The site ball is open, as in the physical freezing test. -/
theorem measure_canonicalSubperiodLiftedMeasure_closeFailure_eq_cutLaw (b : Box) (v : Interaction)
    (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {m : ℕ} (S : Finset (Child m)) (phase : Fin 3) :
    canonicalSubperiodLiftedMeasure b v T l hr {p | ∀ i ∈ S,
      canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i p} =
      canonicalCutLaw b v T {x | ∀ i ∈ S, subperiodConfigurationClosePair b
        {y | torusDistance b.side (torusMeshCenter b.side i) y < 200 * radius} clearance x} := by
  let A (i : Child m) : Set (Torus b.side) :=
    {y | torusDistance b.side (torusMeshCenter b.side i) y < 200 * radius}
  let U : Set (Configuration b) := {x | ∀ i ∈ S, subperiodConfigurationClosePair b (A i) clearance x}
  have hA (i : Child m) : MeasurableSet (A i) := by
    have hEq : A i = {y | torusDistance b.side y (torusMeshCenter b.side i) < 200 * radius} := by
      ext y
      simp only [A, mem_ofPred_eq, torusDistance_comm]
    rw [hEq]
    exact measurableSet_lt (continuous_torusDistance_right b.side (torusMeshCenter b.side i)).measurable measurable_const
  have hU : MeasurableSet U := by
    simp only [U, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_subperiodConfigurationClosePair b (hA i) clearance
  have hRel (π : Equiv.Perm (Fin b.particles)) (x : Configuration b) :
      relabelConfiguration b π x ∈ U ↔ x ∈ U := by
    simp only [U, mem_ofPred_eq, subperiodConfigurationClosePair_relabel]
  have hEvent : {p | ∀ i ∈ S, canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i p} =
      canonicalSubperiodPhaseConfiguration b phase ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, U, A, canonicalSubperiodSiteCloseFailure_iff]
  rw [hEvent]
  exact measure_canonicalSubperiodLiftedMeasure_phaseConfiguration_eq_cutLaw b v T hl hr ht hZ phase U hU hRel

end
end BoseEinstein

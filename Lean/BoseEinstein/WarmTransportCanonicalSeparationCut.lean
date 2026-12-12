import BoseEinstein.WarmTransportCanonicalSiteProbability
import BoseEinstein.CanonicalSubperiodPhaseStationarity

/-! The two physical warm separation tests have the common stationary cut law. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

open private measurableSet_warmTransportOpenSiteBall from BoseEinstein.WarmTransportCanonicalSiteProbability

/-- Each of the two warm endpoint configurations has the physical position-cut law. -/
theorem measure_warmTransportHalfClosePair_eq_cutLaw (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (r s : ℝ) (x : Torus b.side) (u : Time) :
    canonicalLoopMeasure b v T {p | canonicalPhaseClosePair b u (warmTransportOpenSiteBall b r x) s
      (canonicalLoopHalfPath b T false p)} =
      canonicalCutLaw b v T {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s p} := by
  let A := warmTransportOpenSiteBall b r x
  let E : Set (Configuration b) := {p | subperiodConfigurationClosePair b A s p}
  let G (p : CanonicalLoopSample b) := canonicalLoopHalfPath b T false p
  let F (p : ConfigurationPath b.particles b.side) := p u
  have hA : MeasurableSet A := measurableSet_warmTransportOpenSiteBall b r x
  have hE : MeasurableSet E := measurableSet_subperiodConfigurationClosePair b hA s
  have hF : Measurable F := (continuous_eval_const u).measurable
  change canonicalLoopMeasure b v T (G ⁻¹' (F ⁻¹' E)) = canonicalCutLaw b v T E
  rw [← Measure.map_apply (measurable_canonicalLoopHalfPath b T false) (hF hE),
    (measurePreserving_canonicalLoopHalfPath b v T false).map_eq,
    ← Measure.map_apply hF hE]
  exact congrArg (fun μ : Measure (Configuration b) ↦ μ E)
    (map_canonicalHalfPathMeasure_phase_eq_cutLaw b v T hZ u)

/-- A single position-cut estimate controls the bad separation of the two
endpoint phases in the warm site test. -/
theorem canonicalLoopMeasure_real_warmTransportHalfSeparationFail_le_cutLaw
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (r s : ℝ) (x : Torus b.side) :
    (canonicalLoopMeasure b v T).real {p | WarmTransportHalfSeparationFail b T r s x p} ≤
      2 * (canonicalCutLaw b v T).real
        {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s p} := by
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let E (u : Time) : Set (CanonicalLoopSample b) := {p |
    canonicalPhaseClosePair b u (warmTransportOpenSiteBall b r x) s (canonicalLoopHalfPath b T false p)}
  have hEq (u : Time) := congrArg ENNReal.toReal (measure_warmTransportHalfClosePair_eq_cutLaw b v T hZ r s x u)
  change (canonicalLoopMeasure b v T).real (E 0 ∪ E 1) ≤ _
  simpa only [E, hEq, two_mul, measureReal_def] using
    (measureReal_union_le (μ := canonicalLoopMeasure b v T) (E 0) (E 1))

end
end BoseEinstein

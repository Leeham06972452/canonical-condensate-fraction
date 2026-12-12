import BoseEinstein.SparseProbeWarmCanonicalBinFamily
import BoseEinstein.SparseProbeWarmBathPrefixDrift
import BoseEinstein.SparseProbeInitialRetainedBathMeanAE

/-! The canonical initial proposal and exact midpoint separation used
by the averaged initial bath estimate. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped Classical ENNReal

noncomputable section

/-- The normalized initial proposal in the old bath's direction. -/
def sparseProbeWarmCanonicalPrefixPath (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (d : Fin 2) (cutoff : Time) (ω : CanonicalLoopSample b × Torus b.side × Bridge.Noise) : ConfigurationPath 1 b.side :=
  if hLong : halfPieces k < rootedCycleLength ω.1.1 r then
    let s := sparseWholePeriodStitch b T k ω.1.1 r hLong
    let root := sparseWholePeriodActiveRoot b T k ω.1.1 r hLong
    let z := (s.splitRootExposed root (s.vertexRecords ω.1.2.1).2).2
    s.sparseWholePeriodDirectBathPrefix root z (fun e ↦ s.sparseWholePeriodCenteredEnd root z e ω.2.1) d cutoff ω.2.2
  else 0

/-- An old particle is eligible at the anchor cut exactly if its
same-phase slot is exterior to the replaced segment. -/
def sparseProbeWarmCanonicalPrefixEligible (b : Box) (T : Temperature) (k : ℕ) (r : Fin b.particles)
    (d : Fin 2) (i : Fin b.particles) (old : CanonicalLoopSample b) : Prop :=
  if hLong : halfPieces k < rootedCycleLength old.1 r then
    (decide (d = 1), i) ∈ (sparseWholePeriodStitch b T k old.1 r hLong).Exterior
  else False

theorem measurableSet_sparseProbeWarmCanonicalPrefixEligible (b : Box) (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (d : Fin 2) (i : Fin b.particles) :
    MeasurableSet {old | sparseProbeWarmCanonicalPrefixEligible b T k r d i old} := by
  let E := {σ : Equiv.Perm (Fin b.particles) | if hLong : halfPieces k < rootedCycleLength σ r then
    (decide (d = 1), i) ∈ (sparseWholePeriodStitch b T k σ r hLong).Exterior else False}
  exact (MeasurableSet.of_discrete (s := E)).preimage measurable_fst

set_option maxHeartbeats 1100000 in
theorem measurable_sparseProbeWarmCanonicalPrefixPath (b : Box) (T : Temperature) (k : ℕ)
    (r : Fin b.particles) (d : Fin 2) (cutoff : Time) :
    Measurable (sparseProbeWarmCanonicalPrefixPath b T k r d cutoff) := by
  let A := Equiv.Perm (Fin b.particles)
  let B := LoopPathSample b × Torus b.side × Bridge.Noise
  let F (ω : A × B) := sparseProbeWarmCanonicalPrefixPath b T k r d cutoff ((ω.1, ω.2.1), ω.2.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro σ
    by_cases hLong : halfPieces k < rootedCycleLength σ r
    · let s := sparseWholePeriodStitch b T k σ r hLong
      let root := sparseWholePeriodActiveRoot b T k σ r hLong
      let Z (ω : B) := (s.splitRootExposed root (s.vertexRecords ω.1.1).2).2
      let Y (ω : B) : (s.RootRemovedExposed root → Torus b.side) × Torus b.side := (Z ω, ω.2.1)
      have hZ : Measurable Z := (s.splitRootExposed root).measurable.snd.comp
        (s.vertexRecords.measurable.snd.comp measurable_fst.fst)
      have hY : Measurable Y := hZ.prodMk measurable_snd.fst
      have hU : Measurable (fun ω : B ↦ localTorusPositionLift b.side (s.sparseWholePeriodAnchor root (Z ω) (d = 0))) :=
        (measurePreserving_localTorusPositionLift b.side).measurable.comp
          ((s.measurable_sparseWholePeriodAnchor root (d = 0)).comp hZ)
      have hV : Measurable (fun ω : B ↦ s.sparseWholePeriodCenteredEnd root (Z ω) d ω.2.1) := by
        change Measurable ((fun p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side ↦
          s.sparseWholePeriodCenteredEnd root p.1 d p.2) ∘ Y)
        exact (s.measurable_sparseWholePeriodCenteredEnd_joint root d).comp hY
      have hPath : Measurable (fun ω : B ↦ configurationPrefix 1 b.side (sparseProbeWarmAnchorPrefixTime k cutoff)
          (openArmPinnedSamplePath b.side s.armDuration.val
            (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root (Z ω) (d = 0)),
              s.sparseWholePeriodCenteredEnd root (Z ω) d ω.2.1, ω.2.2))) :=
        (configurationPrefix_continuous _ _ _).measurable.comp ((measurable_openArmPinnedSamplePath _ _).comp
          (hU.prodMk (hV.prodMk measurable_snd.snd)))
      simpa only [F, sparseProbeWarmCanonicalPrefixPath, sparseWholePeriodDirectBathPrefix, hLong, dite_true, Z, s, root]
        using hPath
    · simp only [F, sparseProbeWarmCanonicalPrefixPath, hLong, dite_false]
      exact measurable_const
  let G (ω : CanonicalLoopSample b × Torus b.side × Bridge.Noise) : A × B := (ω.1.1, ω.1.2, ω.2)
  have hG : Measurable G := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact hF.comp hG

/-- The exact midpoint identity passes from the canonical closed law
to the true tilted bath law. -/
theorem sparseProbeWarmCanonicalBath_midpoint_ae (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (branch : Bool) :
    ∀ᵐ old ∂canonicalStaticFieldTiltedLaw b v T w (-1),
      (pathEndpoints b (canonicalLoopHalfPath b T branch old)).1 = old.2.1.1 := by
  have h := (canonicalLoopHalfPath_endpoints_ae b v T branch).mono (fun _ h ↦ congrArg Prod.fst h)
  exact (withDensity_absolutelyContinuous _ _).ae_le h

end
end BoseEinstein

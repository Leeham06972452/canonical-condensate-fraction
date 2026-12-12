import BoseEinstein.PathEvaluation
import BoseEinstein.SoftPathControl

/-!
# Pullback from the path law to the Wiener samples

The free path law is a pushforward of the fixed Wiener sample measure.
Pullback commutes with endpoint evaluation, and the initial endpoint
is the starting configuration almost everywhere.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal InnerProductSpace

noncomputable section

def sampledTrajectory (b : Box) (t : ℝ) (p : WienerSample b) :
    ConfigurationPath b.particles b.side :=
  freeTrajectory b.particles b.side t p.1 p.2

theorem sampledTrajectory_preserving (b : Box) (t : ℝ) :
    MeasurePreserving (sampledTrajectory b t) (wienerSampleMeasure b) (freePathLaw b.particles b.side t) :=
  ⟨(freeTrajectory_continuous b.particles b.side t).measurable, rfl⟩

def samplePathPull (b : Box) (t : ℝ) :
    FreePathL2 b.particles b.side t →ₗᵢ[ℂ] WienerSampleL2 b :=
  Lp.compMeasurePreservingₗᵢ ℂ (sampledTrajectory b t) (sampledTrajectory_preserving b t)

theorem samplePathPull_ae (b : Box) (t : ℝ) (f : FreePathL2 b.particles b.side t) :
    samplePathPull b t f =ᵐ[wienerSampleMeasure b] fun p ↦ f (sampledTrajectory b t p) :=
  Lp.coeFn_compMeasurePreserving f (sampledTrajectory_preserving b t)

theorem samplePathPull_endpointPull (b : Box) (t : ℝ) (u : Time) (g : ConfigurationL2 b) :
    samplePathPull b t (endpointPull b.particles b.side t u g) = samplePull b t u g := by
  apply Lp.ext
  filter_upwards [samplePathPull_ae b t (endpointPull b.particles b.side t u g),
    (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae (endpointPull_ae b.particles b.side t u g),
    samplePull_ae b t u g] with p hPath hEnd hSample
  rw [hPath, hEnd, hSample]
  rfl

theorem samplePull_initial (b : Box) (t : ℝ) (f : ConfigurationL2 b) :
    samplePull b t 0 f = samplePull b 0 0 f := by
  apply Lp.ext
  filter_upwards [samplePull_ae b t 0 f, samplePull_ae b 0 0 f, samplePosition_initial_ae b t]
    with p ht hzero h
  rw [ht, hzero, h, samplePosition_zero_time]

theorem sampleInitial_adjoint_samplePathPull (b : Box) (t : ℝ) (u : FreePathL2 b.particles b.side t) :
    (samplePull b 0 0).toContinuousLinearMap.adjoint (samplePathPull b t u) =
      (endpointPull b.particles b.side t 0).toContinuousLinearMap.adjoint u := by
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪samplePull b 0 0 f, samplePathPull b t u⟫_ℂ = ⟪endpointPull b.particles b.side t 0 f, u⟫_ℂ
  rw [← samplePull_initial b t f, ← samplePathPull_endpointPull b t 0 f,
    (samplePathPull b t).inner_map_map]

theorem samplePathPull_softPathMultiplier_ae (b : Box) (v : BoundedRepulsion) {t : ℝ}
    (ht : 0 ≤ t) (f : FreePathL2 b.particles b.side t) :
    samplePathPull b t (softPathMultiplier b v t ht f) =ᵐ[wienerSampleMeasure b]
      fun p ↦ (softPathWeight b v t (sampledTrajectory b t p) : ℂ) * samplePathPull b t f p := by
  filter_upwards [samplePathPull_ae b t (softPathMultiplier b v t ht f),
    (sampledTrajectory_preserving b t).quasiMeasurePreserving.ae (softPathMultiplier_ae_eq b v ht f),
    samplePathPull_ae b t f] with p hPath hWeight hf
  rw [hPath, hWeight, hf]

end
end BoseEinstein

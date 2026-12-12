import BoseEinstein.SampledPathPairing
import OAI.Analysis.HardSphere.Bridges.BridgeResidual

/-!
# Brownian bridges and physical endpoint displacements

The labelled free path law decomposes into the initial configuration,
independent Euclidean Gaussian displacements of variance twice the
elapsed time, and independent pinned Brownian bridges. The unfolded
displacements retain the winding information after projection to the torus.
-/

namespace BoseEinstein

open MeasureTheory Filter ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

abbrev ConfigurationDisplacement (b : Box) := Direction b → ℝ

def displacementLaw (b : Box) (t : ℝ) : Measure (ConfigurationDisplacement b) :=
  Measure.pi (fun _ ↦ gaussianReal 0 (2 * t).toNNReal)

instance displacementLaw_probability (b : Box) (t : ℝ) : IsProbabilityMeasure (displacementLaw b t) := by
  unfold displacementLaw
  infer_instance

abbrev BridgeSample (b : Box) :=
  (ConfigurationDisplacement b × CoordinatePaths b.particles) × Configuration b

abbrev bridgeSampleMeasure (b : Box) (t : ℝ) : Measure (BridgeSample b) :=
  ((displacementLaw b t).prod (coordinateBridge b.particles)).prod volume

def displaceConfiguration (b : Box) (X : Configuration b) (z : ConfigurationDisplacement b) :
    Configuration b :=
  fun i j ↦ X i j + (z (i, j) : AddCircle b.side.val)

/-- The torus path with given unfolded displacement and bridge noise. -/
def bridgeTrajectory (b : Box) (t : ℝ) (p : BridgeSample b) : ConfigurationPath b.particles b.side :=
  ⟨fun u ↦ displaceConfiguration b p.2
    (fun j ↦ (u : ℝ) * p.1.1 j + Real.sqrt (2 * t) * p.1.2 j u), by
      unfold displaceConfiguration
      fun_prop⟩

theorem continuous_bridgeTrajectory (b : Box) (t : ℝ) : Continuous (bridgeTrajectory b t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : BridgeSample b × Time ↦ displaceConfiguration b p.1.2
    (fun j ↦ (p.2 : ℝ) * p.1.1.1 j + Real.sqrt (2 * t) * p.1.1.2 j p.2))
  unfold displaceConfiguration
  fun_prop

private theorem scaleGaussian_preserving (b : Box) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (fun z : ConfigurationDisplacement b ↦ fun j ↦ Real.sqrt (2 * t) * z j)
      (gaussianCoordinates b.particles) (displacementLaw b t) := by
  have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt (2 * t))
  have hvar : (⟨(Real.sqrt (2 * t)) ^ 2, sq_nonneg _⟩ : NNReal) = (2 * t).toNNReal := by
    apply Subtype.ext
    change (Real.sqrt (2 * t)) ^ 2 = ((2 * t).toNNReal : ℝ)
    exact (Real.sq_sqrt (by positivity)).trans (Real.coe_toNNReal _ (by positivity)).symm
  have hscalar : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (2 * t) * z) =
      gaussianReal 0 (2 * t).toNNReal := by
    have he : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (2 * t) * z) =
        gaussianReal 0 (NNReal.mk ((Real.sqrt (2 * t)) ^ 2) (sq_nonneg _)) := by
      simpa only [id_eq, mul_zero, mul_one] using h.map_eq
    exact he.trans (congrArg (gaussianReal 0) hvar)
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianCoordinates, displacementLaw, Measure.pi_map_pi
    (f := fun _ z ↦ Real.sqrt (2 * t) * z) (fun _ ↦ by fun_prop)]
  simp only [hscalar]

/-- Disintegrating the free path law by independent physical endpoint increments. -/
theorem bridgeTrajectory_preserving (b : Box) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (bridgeTrajectory b t) (bridgeSampleMeasure b t)
      (freePathLaw b.particles b.side t) := by
  let μ : Measure (BridgeSample b) := ((gaussianCoordinates b.particles).prod (coordinateBridge b.particles)).prod volume
  let P : BridgeSample b → BridgeSample b := Prod.map
    (Prod.map (fun z : ConfigurationDisplacement b ↦ fun j ↦ Real.sqrt (2 * t) * z j) id) id
  let R : BridgeSample b → WienerSample b := Prod.map (reconstructCoordinates b.particles) id
  have hp : MeasurePreserving P μ (bridgeSampleMeasure b t) :=
    ((scaleGaussian_preserving b ht).prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _)
  have hr : MeasurePreserving R μ (wienerSampleMeasure b) :=
    (reconstructCoordinates_preserving b.particles).prod (MeasurePreserving.id _)
  have hs := sampledTrajectory_preserving b t
  have hB : Measurable (bridgeTrajectory b t) := (continuous_bridgeTrajectory b t).measurable
  have he : bridgeTrajectory b t ∘ P = sampledTrajectory b t ∘ R := by
    funext p
    apply ContinuousMap.ext
    intro u
    funext i j
    change p.2 i j + (((u : ℝ) * (Real.sqrt (2 * t) * p.1.1 (i, j)) +
        Real.sqrt (2 * t) * p.1.2 (i, j) u : ℝ) : AddCircle b.side.val) =
      p.2 i j + ((Real.sqrt (2 * t) * reconstructCoordinates b.particles p.1 (i, j) u : ℝ) : AddCircle b.side.val)
    simp only [reconstructCoordinates, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, linearPath, ContinuousMap.coe_mk]
    congr 2
    ring
  refine ⟨hB, ?_⟩
  rw [← hp.map_eq, Measure.map_map hB hp.measurable, he, ← Measure.map_map hs.measurable hr.measurable,
    hr.map_eq, hs.map_eq]

/-- The bridge path starts at the input configuration and ends at its
Gaussian translate, including every winding on the torus. -/
theorem bridgeTrajectory_endpoints_ae (b : Box) (t : ℝ) :
    ∀ᵐ p ∂bridgeSampleMeasure b t, bridgeTrajectory b t p 0 = p.2 ∧
      bridgeTrajectory b t p 1 = displaceConfiguration b p.2 p.1.1 := by
  have hβ := (Measure.quasiMeasurePreserving_fst (μ := (displacementLaw b t).prod
    (coordinateBridge b.particles)) (ν := (volume : Measure (Configuration b)))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := displacementLaw b t) (ν := coordinateBridge b.particles)).ae
        (coordinateBridge_endpoints b.particles))
  filter_upwards [hβ] with p hp
  constructor <;> ext i j
  · change p.2 i j + (((0 : ℝ) * p.1.1 (i, j) + Real.sqrt (2 * t) * p.1.2 (i, j) 0 : ℝ) :
      AddCircle b.side.val) = p.2 i j
    simp [(hp (i, j)).1]
  · change p.2 i j + (((1 : ℝ) * p.1.1 (i, j) + Real.sqrt (2 * t) * p.1.2 (i, j) 1 : ℝ) :
      AddCircle b.side.val) = p.2 i j + (p.1.1 (i, j) : AddCircle b.side.val)
    simp [(hp (i, j)).2]

theorem integral_bridge_weighted_endpoints (b : Box) {t : ℝ} (ht : 0 ≤ t)
    {f g : Configuration b → ℂ} (hf : Measurable f) (hg : Measurable g)
    {w : ConfigurationPath b.particles b.side → ℂ} (hw : Measurable w) :
    (∫ ω, star (f (ω 0)) * w ω * g (ω 1) ∂freePathLaw b.particles b.side t) =
      ∫ p, star (f p.2) * w (bridgeTrajectory b t p) *
        g (displaceConfiguration b p.2 p.1.1) ∂bridgeSampleMeasure b t := by
  have h := bridgeTrajectory_preserving b ht
  have hF : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ star (f (ω 0)) * w ω * g (ω 1)) :=
    (((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
      (hf.comp (continuous_eval_const (0 : Time)).measurable)).mul hw).mul
      (hg.comp (continuous_eval_const (1 : Time)).measurable)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [bridgeTrajectory_endpoints_ae b t] with p hp
  rw [hp.1, hp.2]

end
end BoseEinstein

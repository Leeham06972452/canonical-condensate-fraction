import BoseEinstein.EndpointKernel
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Fixed-start Brownian expectations and endpoint kernel rows
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The weighted Brownian expectation with a prescribed initial configuration. -/
def freeWienerEndpointAverage (b : Box) (t : ℝ)
    (w : ConfigurationPath b.particles b.side → ℝ≥0∞) (f : LabelledEndpoints b → ℝ≥0∞)
    (X : Configuration b) : ℝ≥0∞ :=
  ∫⁻ u, w (freeTrajectory b.particles b.side t u X) * f (X, freeTrajectory b.particles b.side t u X 1)
    ∂coordinateWiener b.particles

theorem measurable_freeWienerEndpointAverage (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (freeWienerEndpointAverage b t w f) := by
  let Φ (p : Configuration b × CoordinatePaths b.particles) := freeTrajectory b.particles b.side t p.2 p.1
  have hΦ : Measurable Φ := (freeTrajectory_continuous b.particles b.side t).measurable.comp measurable_swap
  have h := (hw.comp hΦ).mul (hf.comp
    (measurable_fst.prodMk ((continuous_eval_const (1 : Time)).measurable.comp hΦ)))
  exact h.lintegral_prod_right'

set_option maxHeartbeats 800000 in
theorem lintegral_freeWienerEndpointAverage (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, freeWienerEndpointAverage b t w f X) =
      ∫⁻ p, bridgeEndpointKernel b t w p * f p ∂EndpointVolume b := by
  let F (p : WienerSample b) := w (sampledTrajectory b t p) * f (p.2, sampledTrajectory b t p 1)
  let G (ω : ConfigurationPath b.particles b.side) := w ω * f (pathEndpoints b ω)
  have hP := sampledTrajectory_preserving b t
  have hF : Measurable F := (hw.comp hP.measurable).mul (hf.comp
    (measurable_snd.prodMk ((continuous_eval_const (1 : Time)).measurable.comp hP.measurable)))
  have hG : Measurable G := hw.mul (hf.comp (measurable_pathEndpoints b))
  calc
    _ = ∫⁻ p, F p ∂wienerSampleMeasure b := (lintegral_prod_symm' F hF).symm
    _ = ∫⁻ p, G (sampledTrajectory b t p) ∂wienerSampleMeasure b := by
      apply lintegral_congr_ae
      filter_upwards [samplePosition_initial_ae b t] with p hp
      change sampledTrajectory b t p 0 = p.2 at hp
      simp only [F, G, pathEndpoints, hp]
    _ = ∫⁻ ω, G ω ∂freePathLaw b.particles b.side t := hP.lintegral_comp hG
    _ = _ := lintegral_freePath_weightedEndpoints b ht hw hf

set_option maxHeartbeats 950000 in
/-- The fixed-start average is almost everywhere the corresponding row
of the weighted endpoint kernel. -/
theorem freeWienerEndpointAverage_eq_kernelRow_ae (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    freeWienerEndpointAverage b t w f =ᵐ[(volume : Measure (Configuration b))]
      fun X ↦ ∫⁻ Y, bridgeEndpointKernel b t w (X, Y) * f (X, Y) := by
  let K := bridgeEndpointKernel b t w
  have hK : Measurable K := measurable_bridgeEndpointKernel b t hw
  exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (measurable_freeWienerEndpointAverage b t hw hf).aemeasurable
    ((hK.mul hf).lintegral_prod_right').aemeasurable (fun S hS _ ↦ by
      let f' : LabelledEndpoints b → ℝ≥0∞ := (Prod.fst ⁻¹' S).indicator f
      have hf' : Measurable f' := hf.indicator (measurable_fst hS)
      calc
        _ = ∫⁻ X, freeWienerEndpointAverage b t w f' X := by
          rw [← lintegral_indicator hS]
          apply lintegral_congr
          intro X
          by_cases hx : X ∈ S <;> simp [f', freeWienerEndpointAverage, hx]
        _ = ∫⁻ p, K p * f' p ∂EndpointVolume b := lintegral_freeWienerEndpointAverage b ht hw hf'
        _ = _ := by
          have hJ : Measurable (fun p : LabelledEndpoints b ↦ K p * f' p) := hK.mul hf'
          rw [lintegral_prod _ hJ.aemeasurable, ← lintegral_indicator hS]
          apply lintegral_congr
          intro X
          by_cases hx : X ∈ S <;> simp [f', K, hx])

end
end BoseEinstein

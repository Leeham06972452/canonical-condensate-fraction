import BoseEinstein.SubperiodTorusCut
import BoseEinstein.WeightedEndpointComposition

/-! # Pointwise fixed-start and two-slice identities for weighted bridges -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private lintegral_displacement_bridge from BoseEinstein.EndpointKernel
open private scaleGaussian_preserving from BoseEinstein.BridgeDisintegration

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Integrating the endpoint of an unnormalized weighted bridge gives
the free Wiener expectation for every fixed initial point. -/
theorem lintegral_bridgeEndpointKernel_row_eq_fixedStart (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) (X : Configuration b) :
    (∫⁻ Y, bridgeEndpointKernel b t w (X, Y)) =
      ∫⁻ u, w (freeTrajectory b.particles b.side t u X) ∂coordinateWiener b.particles := by
  let D := ConfigurationDisplacement b
  let W := CoordinatePaths b.particles
  let H (p : D × W) := w (bridgeTrajectory b t (p, X))
  let S : D × W → D × W := Prod.map (fun z j ↦ Real.sqrt (2 * t) * z j) id
  let R := reconstructCoordinates b.particles
  have hH : Measurable H := hw.comp ((continuous_bridgeTrajectory b t).measurable.comp
    (measurable_id.prodMk measurable_const))
  have hS : MeasurePreserving S ((gaussianCoordinates b.particles).prod (coordinateBridge b.particles))
      ((displacementLaw b t).prod (coordinateBridge b.particles)) :=
    (scaleGaussian_preserving b ht.le).prod (MeasurePreserving.id _)
  have hR : MeasurePreserving R ((gaussianCoordinates b.particles).prod (coordinateBridge b.particles))
      (coordinateWiener b.particles) := reconstructCoordinates_preserving b.particles
  have hFree : Measurable (fun u : W ↦ w (freeTrajectory b.particles b.side t u X)) :=
    hw.comp ((freeTrajectory_continuous b.particles b.side t).measurable.comp (measurable_id.prodMk measurable_const))
  calc
    _ = ∫⁻ z, bridgeWeightAverage b t w X z ∂displacementLaw b t := by
      simpa only [mul_one] using (lintegral_displacement_bridge b ht hw
        (f := fun _ ↦ 1) measurable_const X).symm
    _ = ∫⁻ p, H p ∂(displacementLaw b t).prod (coordinateBridge b.particles) :=
      (lintegral_prod H hH.aemeasurable).symm
    _ = ∫⁻ p, H (S p) ∂(gaussianCoordinates b.particles).prod (coordinateBridge b.particles) :=
      (hS.lintegral_comp hH).symm
    _ = ∫⁻ p, w (freeTrajectory b.particles b.side t (R p) X)
        ∂(gaussianCoordinates b.particles).prod (coordinateBridge b.particles) := by
      apply lintegral_congr
      intro p
      apply congrArg w
      apply ContinuousMap.ext
      intro u
      funext i j
      change X i j + (((u : ℝ) * (Real.sqrt (2 * t) * p.1 (i, j)) +
          Real.sqrt (2 * t) * p.2 (i, j) u : ℝ) : AddCircle b.side.val) =
        X i j + ((Real.sqrt (2 * t) * R p (i, j) u : ℝ) : AddCircle b.side.val)
      simp only [R, reconstructCoordinates, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, linearPath, ContinuousMap.coe_mk]
      congr 2
      ring
    _ = _ := hR.lintegral_comp hFree

private theorem freeEndpoint_mul_lintegral_pinned_eq_weighted (b : Box) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints b) {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    bridgeEndpointKernel b t (fun _ ↦ 1) e * (∫⁻ ω, w ω ∂freePinnedPathLaw b t e) =
      bridgeEndpointKernel b t w e := by
  obtain ⟨hPos, hFin⟩ := freeEndpointKernel_pos_ne_top b ht e
  rw [lintegral_freePinnedPathLaw b t e hw, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hPos.ne' hFin, one_mul]

set_option maxHeartbeats 1600000 in
/-- The split bridge identity at every pair of physical torus pins,
including the sum over all windings. -/
theorem bridgeEndpointKernel_subperiodCut_product (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) {w₁ w₂ : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂) :
    let u := subperiodCutTime l r hl hr
    bridgeEndpointKernel b (l + r)
        (fun ω ↦ w₁ (configurationPrefix b.particles b.side u ω) *
          w₂ (configurationSuffix b.particles b.side u ω)) e =
      ∫⁻ Y, bridgeEndpointKernel b l w₁ (e.1, Y) * bridgeEndpointKernel b r w₂ (Y, e.2) := by
  intro u
  let F (p : SubperiodCutPaths b) := w₁ p.2.1 * w₂ p.2.2
  have hF : Measurable F := (h₁.comp measurable_snd.fst).mul (h₂.comp measurable_snd.snd)
  have hCut := freePinnedPathLaw_subperiodCut b hl hr e hF
  dsimp only at hCut
  have hComp : Measurable (fun ω ↦ F (subperiodCutPaths b u ω)) :=
    hF.comp (measurable_subperiodCutPaths b u)
  rw [freeEndpoint_mul_lintegral_pinned_eq_weighted b (add_pos hl hr) e hComp] at hCut
  refine hCut.trans ?_
  apply lintegral_congr
  intro Y
  have : IsProbabilityMeasure (freePinnedPathLaw b r (Y, e.2)) :=
    isProbabilityMeasure_freePinnedPathLaw b hr (Y, e.2)
  change (bridgeEndpointKernel b l (fun _ ↦ 1) (e.1, Y) *
      bridgeEndpointKernel b r (fun _ ↦ 1) (Y, e.2)) *
    (∫⁻ p, w₁ p.1 * w₂ p.2 ∂(freePinnedPathLaw b l (e.1, Y)).prod (freePinnedPathLaw b r (Y, e.2))) = _
  rw [lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable, mul_mul_mul_comm,
    freeEndpoint_mul_lintegral_pinned_eq_weighted b hl _ h₁,
    freeEndpoint_mul_lintegral_pinned_eq_weighted b hr _ h₂]

end
end BoseEinstein

import BoseEinstein.FreeWienerEndpointAverage
import BoseEinstein.WeightedFreePathAverage

/-!
# Composition of endpoint kernels across weighted time slices
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def nextSliceEndpointAverage (b : Box) (t : ℝ)
    (w : ConfigurationPath b.particles b.side → ℝ≥0∞) (f : LabelledEndpoints b → ℝ≥0∞)
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  freeWienerEndpointAverage b t w (fun q ↦ f (p.1, q.2)) p.2

private theorem measurable_nextSliceEndpointAverage (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (nextSliceEndpointAverage b t w f) := by
  let P (p : LabelledEndpoints b × CoordinatePaths b.particles) :=
    freeTrajectory b.particles b.side t p.2 p.1.2
  have hP : Measurable P := (freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk measurable_fst.snd)
  exact ((hw.comp hP).mul (hf.comp (measurable_fst.fst.prodMk
    ((continuous_eval_const (1 : Time)).measurable.comp hP)))).lintegral_prod_right'

set_option maxHeartbeats 1050000 in
private theorem freeWienerEndpointAverage_splitTime (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w₁ w₂ : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) (X : Configuration b) :
    let u := splitTime s t hs ht
    freeWienerEndpointAverage b (s + t) (fun ω ↦
      w₁ (configurationPrefix b.particles b.side u ω) * w₂ (configurationSuffix b.particles b.side u ω)) f X =
      freeWienerEndpointAverage b s w₁ (nextSliceEndpointAverage b t w₂ f) X := by
  intro u
  let P := ConfigurationPath b.particles b.side
  let Ω := CoordinatePaths b.particles
  let Ψ (p : P × P) := w₁ p.1 * (w₂ p.2 * f (X, p.2 1))
  let W (w : Ω × Ω) : P × P :=
    let ω := freeTrajectory b.particles b.side s w.1 X
    (ω, freeTrajectory b.particles b.side t w.2 (ω 1))
  let F := Ψ ∘ W
  let S (w : Ω) := (fun i ↦ normalizedPrefix u (w i), fun i ↦ normalizedSuffix u (w i))
  have hW := split_fixedTrajectory_measurable b.particles b.side s t X
  have hΨ : Measurable Ψ := (h₁.comp measurable_fst).mul ((h₂.comp measurable_snd).mul
    (hf.comp (measurable_const.prodMk ((continuous_eval_const (1 : Time)).measurable.comp measurable_snd))))
  have hF : Measurable F := hΨ.comp hW
  have hS : MeasurePreserving S (coordinateWiener b.particles)
      ((coordinateWiener b.particles).prod (coordinateWiener b.particles)) :=
    coordinateSplit_preserving b.particles u (splitTime_pos s t hs ht) (splitTime_lt_one s t hs ht)
  calc
    _ = ∫⁻ w, F (S w) ∂coordinateWiener b.particles := by
      apply lintegral_congr
      intro w
      let ω := freeTrajectory b.particles b.side (s + t) w X
      have hEnd : configurationSuffix b.particles b.side u ω 1 = ω 1 := by
        simp only [configurationSuffix, ContinuousMap.comp_apply, suffixTime_one]
      change w₁ (configurationPrefix b.particles b.side u ω) * w₂ (configurationSuffix b.particles b.side u ω) *
        f (X, ω 1) = F (S w)
      calc
        _ = Ψ (configurationPrefix b.particles b.side u ω, configurationSuffix b.particles b.side u ω) := by
          simp only [Ψ, mul_assoc, hEnd]
        _ = _ := congrArg Ψ (split_fixedTrajectory b.particles b.side s t hs ht w X)
    _ = ∫⁻ p, F p ∂(coordinateWiener b.particles).prod (coordinateWiener b.particles) := hS.lintegral_comp hF
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂coordinateWiener b.particles ∂coordinateWiener b.particles :=
      lintegral_prod F hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      let ω := freeTrajectory b.particles b.side s x X
      let T (y : Ω) := freeTrajectory b.particles b.side t y (ω 1)
      have hT : Measurable T := (freeTrajectory_continuous b.particles b.side t).measurable.comp
        (measurable_id.prodMk measurable_const)
      have h : Measurable (fun y ↦ w₂ (T y) * f (X, T y 1)) := (h₂.comp hT).mul (hf.comp
        (measurable_const.prodMk ((continuous_eval_const (1 : Time)).measurable.comp hT)))
      exact lintegral_const_mul (w₁ ω) h

set_option maxHeartbeats 1450000 in
private theorem lintegral_bridgeEndpointKernel_compose (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w₁ w₂ : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    let u := splitTime s t hs ht
    let w := fun ω ↦ w₁ (configurationPrefix b.particles b.side u ω) *
      w₂ (configurationSuffix b.particles b.side u ω)
    (∫⁻ p, bridgeEndpointKernel b (s + t) w p * f p ∂EndpointVolume b) =
      ∫⁻ p, (∫⁻ Y, bridgeEndpointKernel b s w₁ (p.1, Y) * bridgeEndpointKernel b t w₂ (Y, p.2)) *
        f p ∂EndpointVolume b := by
  intro u w
  let P := Configuration b
  let μ : Measure P := volume
  let K₁ := bridgeEndpointKernel b s w₁
  let K₂ := bridgeEndpointKernel b t w₂
  let D := nextSliceEndpointAverage b t w₂ f
  let K (p : LabelledEndpoints b) := ∫⁻ Y, K₁ (p.1, Y) * K₂ (Y, p.2) ∂μ
  have hW : Measurable w := (h₁.comp (configurationPrefix_continuous b.particles b.side u).measurable).mul
    (h₂.comp (configurationSuffix_continuous b.particles b.side u).measurable)
  have hK₁ : Measurable K₁ := measurable_bridgeEndpointKernel b s h₁
  have hK₂ : Measurable K₂ := measurable_bridgeEndpointKernel b t h₂
  have hD : Measurable D := measurable_nextSliceEndpointAverage b t h₂ hf
  have hK : Measurable K := ((hK₁.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hK₂.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
  calc
    _ = ∫⁻ X, freeWienerEndpointAverage b (s + t) w f X :=
      (lintegral_freeWienerEndpointAverage b (add_pos hs ht) hW hf).symm
    _ = ∫⁻ X, freeWienerEndpointAverage b s w₁ D X :=
      lintegral_congr (freeWienerEndpointAverage_splitTime b hs ht h₁ h₂ hf)
    _ = ∫⁻ p, K₁ p * D p ∂EndpointVolume b := lintegral_freeWienerEndpointAverage b hs h₁ hD
    _ = ∫⁻ X, ∫⁻ Y, K₁ (X, Y) * D (X, Y) ∂μ ∂μ := lintegral_prod _ (hK₁.mul hD).aemeasurable
    _ = ∫⁻ X, ∫⁻ Y, ∫⁻ Z, K₁ (X, Y) * (K₂ (Y, Z) * f (X, Z)) ∂μ ∂μ ∂μ := by
      apply lintegral_congr
      intro X
      let fX (p : LabelledEndpoints b) := f (X, p.2)
      have hfX : Measurable fX := hf.comp (measurable_const.prodMk measurable_snd)
      apply lintegral_congr_ae
      filter_upwards [freeWienerEndpointAverage_eq_kernelRow_ae b ht h₂ hfX] with Y hY
      change D (X, Y) = ∫⁻ Z, K₂ (Y, Z) * f (X, Z) ∂μ at hY
      rw [hY]
      exact (lintegral_const_mul (K₁ (X, Y)) ((hK₂.comp (measurable_const.prodMk measurable_id)).mul
        (hf.comp (measurable_const.prodMk measurable_id)))).symm
    _ = ∫⁻ X, ∫⁻ Z, K (X, Z) * f (X, Z) ∂μ ∂μ := by
      apply lintegral_congr
      intro X
      have h : Measurable (fun p : P × P ↦ K₁ (X, p.1) * (K₂ p * f (X, p.2))) :=
        (hK₁.comp (measurable_const.prodMk measurable_fst)).mul
          (hK₂.mul (hf.comp (measurable_const.prodMk measurable_snd)))
      rw [lintegral_lintegral_swap h.aemeasurable]
      apply lintegral_congr
      intro Z
      simp_rw [← mul_assoc]
      exact lintegral_mul_const _ ((hK₁.comp (measurable_const.prodMk measurable_id)).mul
        (hK₂.comp (measurable_id.prodMk measurable_const)))
    _ = _ := (lintegral_prod _ (hK.mul hf).aemeasurable).symm

set_option maxHeartbeats 1050000 in
/-- The endpoint kernel of two weighted time slices is their composition
almost everywhere with respect to joint endpoint volume. -/
theorem bridgeEndpointKernel_splitTime_ae (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w₁ w₂ : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂) :
    let u := splitTime s t hs ht
    let w := fun ω ↦ w₁ (configurationPrefix b.particles b.side u ω) *
      w₂ (configurationSuffix b.particles b.side u ω)
    bridgeEndpointKernel b (s + t) w =ᵐ[EndpointVolume b]
      fun p ↦ ∫⁻ Y, bridgeEndpointKernel b s w₁ (p.1, Y) * bridgeEndpointKernel b t w₂ (Y, p.2) := by
  intro u w
  have hW : Measurable w := (h₁.comp (configurationPrefix_continuous b.particles b.side u).measurable).mul
    (h₂.comp (configurationSuffix_continuous b.particles b.side u).measurable)
  have hK₁ := measurable_bridgeEndpointKernel b s h₁
  have hK₂ := measurable_bridgeEndpointKernel b t h₂
  have hK : Measurable (fun p : LabelledEndpoints b ↦
      ∫⁻ Y, bridgeEndpointKernel b s w₁ (p.1, Y) * bridgeEndpointKernel b t w₂ (Y, p.2)) :=
    ((hK₁.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hK₂.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (measurable_bridgeEndpointKernel b (s + t) hW).aemeasurable hK.aemeasurable
  intro S hS _
  let f := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  have hInd (g : LabelledEndpoints b → ℝ≥0∞) : S.indicator g = fun p ↦ g p * f p := by
    funext p
    by_cases hp : p ∈ S <;> simp [f, hp]
  rw [hInd, hInd]
  exact lintegral_bridgeEndpointKernel_compose b hs ht h₁ h₂ hf

end
end BoseEinstein

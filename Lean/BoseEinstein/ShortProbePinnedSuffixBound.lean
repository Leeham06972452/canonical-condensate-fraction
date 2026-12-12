import BoseEinstein.SubperiodTorusCut

/-! Conditional bounds for a physical torus bridge suffix. -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A uniform expectation bound for a suffix test passes through the
physical torus bridge's cut disintegration, even with a factor localized
at the cut position. -/
theorem lintegral_freePinnedPathLaw_mul_suffix_le (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (e : LabelledEndpoints b)
    {w : Configuration b → ℝ≥0∞} (hw : Measurable w)
    {G : ConfigurationPath b.particles b.side → ℝ≥0∞} (hG : Measurable G)
    (M : ℝ≥0∞) (hM : ∀ y, (∫⁻ γ, G γ ∂freePinnedPathLaw b r (y, e.2)) ≤ M) :
    let u := subperiodCutTime l r hl hr
    (∫⁻ γ, w (γ u) * G (γ.comp (suffixTime u)) ∂freePinnedPathLaw b (l + r) e) ≤
      M * ∫⁻ γ, w (γ u) ∂freePinnedPathLaw b (l + r) e := by
  intro u
  let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
  let A (y : Configuration b) := K l (e.1, y) * K r (y, e.2)
  let F (q : SubperiodCutPaths b) := w q.1 * G q.2.2
  let hK := freeEndpointKernel_pos_ne_top b (add_pos hl hr) e
  have hF : Measurable F := (hw.comp measurable_fst).mul (hG.comp measurable_snd.snd)
  have hA : Measurable A := ((measurable_bridgeEndpointKernel b l measurable_const).comp
    (measurable_const.prodMk measurable_id)).mul ((measurable_bridgeEndpointKernel b r measurable_const).comp
    (measurable_id.prodMk measurable_const))
  have hCut := freePinnedPathLaw_subperiodCut b hl hr e hF
  have hMid := freePinnedPathLaw_subperiodMidpoint b hl hr e hw
  have hL : K (l + r) e * (∫⁻ γ, w (γ u) * G (γ.comp (suffixTime u)) ∂freePinnedPathLaw b (l + r) e) ≤
      K (l + r) e * (M * ∫⁻ γ, w (γ u) ∂freePinnedPathLaw b (l + r) e) := by
    change K (l + r) e * (∫⁻ γ, F (subperiodCutPaths b u γ) ∂freePinnedPathLaw b (l + r) e) ≤ _
    rw [hCut]
    calc
      _ ≤ ∫⁻ y, (A y * w y) * M := by
        apply lintegral_mono
        intro y
        let μ := freePinnedPathLaw b l (e.1, y)
        let ν := freePinnedPathLaw b r (y, e.2)
        let _ : IsProbabilityMeasure μ := isProbabilityMeasure_freePinnedPathLaw b hl _
        let _ : IsProbabilityMeasure ν := isProbabilityMeasure_freePinnedPathLaw b hr _
        change A y * (∫⁻ p, w y * G p.2 ∂μ.prod ν) ≤ _
        rw [lintegral_prod_mul measurable_const.aemeasurable hG.aemeasurable, lintegral_const, measure_univ,
          mul_one, ← mul_assoc]
        exact mul_le_mul' le_rfl (hM y)
      _ = _ := by
        have hAw : Measurable (fun y ↦ A y * w y) := hA.mul hw
        rw [lintegral_mul_const _ hAw]
        change (∫⁻ y, A y * w y) * M = _
        rw [← hMid]
        change (K (l + r) e * (∫⁻ γ, w (γ u) ∂freePinnedPathLaw b (l + r) e)) * M = _
        ac_rfl
  have hCancel := mul_le_mul' (a := (K (l + r) e)⁻¹) le_rfl hL
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hK.1.ne' hK.2, one_mul, one_mul] at hCancel

end
end BoseEinstein

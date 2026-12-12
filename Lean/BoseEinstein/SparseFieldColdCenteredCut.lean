import BoseEinstein.SparseFieldTiltedStationarity

/-! # A centered subperiod of the physical static-field tilted cut -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

open private recutFieldIntegral recutFieldIntegral_flip recutFieldIntegral_collapse
  lintegral_staticFieldLoopMeasure_firstHalfPhase
  lintegral_canonicalStaticFieldTiltedLaw_firstHalf_eq_cut
  from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

private theorem recutFieldIntegral_center (b : Box) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) {l r t : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : 0 < t) (hRest : 0 < r + t - l)
    (σ : Equiv.Perm (Fin b.particles)) {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    recutFieldIntegral b v w l r t σ g =
      recutFieldIntegral b v w l l (r + t - l) σ g := by
  rw [recutFieldIntegral_flip b v hw l r t, recutFieldIntegral_flip b v hw l l (r + t - l),
    recutFieldIntegral_collapse b v hw hC hr ht σ.symm hg,
    recutFieldIntegral_collapse b v hw hC hl hRest σ.symm hg]
  rw [show l + (r + t - l) = r + t by ring]

/-- The actual tilted cut tested by a nonnegative configuration function
can be recut at the center of a subperiod. The complementary arc keeps the
full interaction and the same static field. -/
theorem lintegral_canonicalStaticFieldTiltedCut_eq_centeredSubperiod
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2)
    {g : Configuration b → ℝ≥0∞} (hg : Measurable g) :
    let K := fun s ↦ wholePeriodInteractingFieldKernel b v s w
    let Y := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    (∫⁻ p, g p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Y⁻¹ * ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          (∫⁻ Q, g Q * K l (e.1, Q) * K l (Q, e.2)) *
            K (T.val⁻¹ - 2 * l) (e.1, relabelConfiguration b σ e.2) ∂EndpointVolume b := by
  intro K Y
  let t := T.val⁻¹ / 2
  let r := t - l
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hr : 0 < r := sub_pos.mpr hShort
  have hSum : l + r = t := add_sub_cancel l t
  let u := splitTime l r hl hr
  have hT : r + t - l = T.val⁻¹ - 2 * l := by
    dsimp only [r, t]
    ring
  have hRest : 0 < r + t - l := by dsimp only [r]; linarith
  calc
    _ = ∫⁻ p, g (canonicalLoopHalfPath b T false p u) ∂canonicalStaticFieldTiltedLaw b v T w (-1) :=
      (lintegral_canonicalStaticFieldTiltedLaw_firstHalf_eq_cut b v T hw hC hZ (-1) u hg).symm
    _ = _ := by
      rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hw hC hZ, lintegral_smul_measure, smul_eq_mul,
        lintegral_staticFieldLoopMeasure_firstHalfPhase b v T hw u hg, ← mul_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      have hCut := wholePeriodInteractingFieldKernel_cut_ae b v hl hr hw hC hg
      rw [hSum] at hCut
      calc
        _ = recutFieldIntegral b v w l r t σ g := by
          apply lintegral_congr_ae
          filter_upwards [hCut] with e he
          exact congrArg (fun x ↦ x * K t (e.1, relabelConfiguration b σ e.2)) he
        _ = recutFieldIntegral b v w l l (r + t - l) σ g :=
          recutFieldIntegral_center b v hw hC hl hr ht hRest σ hg
        _ = _ := by rw [hT]; rfl

end
end BoseEinstein

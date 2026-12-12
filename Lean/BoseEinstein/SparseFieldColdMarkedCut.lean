import BoseEinstein.SparseFieldColdCenteredCut

/-! # Removing incident interactions from the centered marked subperiod -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_wholePeriodFieldWeight from BoseEinstein.SparseFieldWholePeriodRemoval

noncomputable section

/-- The pair of independent field-weighted marked bridges meets the
centered configuration test. -/
def staticFieldCenteredFreeTest (b : Box) (l : ℝ) (w : Torus b.side → ℝ)
    (f : Configuration b → ℝ≥0∞) (e : LabelledEndpoints b) : ℝ≥0∞ :=
  ∫⁻ Q, f Q * wholePeriodFreeFieldKernel b l w (e.1, Q) * wholePeriodFreeFieldKernel b l w (Q, e.2)

theorem measurable_staticFieldCenteredFreeTest (b : Box) (l : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) {f : Configuration b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (staticFieldCenteredFreeTest b l w f) := by
  have hK : Measurable (wholePeriodFreeFieldKernel b l w) :=
    measurable_bridgeEndpointKernel b l (measurable_wholePeriodFieldWeight b l hw)
  exact (((hf.comp measurable_snd).mul (hK.comp (measurable_fst.fst.prodMk measurable_snd))).mul
    (hK.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'

set_option maxHeartbeats 2000000 in
/-- Dropping all incident pairs on the marked subperiod preserves the
full field on both pieces. Integrating out the untested center of the bath
reconstructs its heat kernel over the full subperiod. -/
theorem staticFieldCenteredCut_le_bath_mul_marked_ae
    (b : Box) (v : Interaction) {m k : ℕ} (split : Fin m ⊕ Fin k ≃ Fin b.particles)
    {l : ℝ} (hl : 0 < l) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) {f : Configuration (b.withParticles k) → ℝ≥0∞} (hf : Measurable f) :
    let K := wholePeriodInteractingFieldKernel b v l w
    let A := b.withParticles m
    let B := b.withParticles k
    let E := splitLoopEndpoints b split
    let S := splitCycleConfiguration b split
    ∀ᵐ e ∂EndpointVolume b,
      (∫⁻ Q, f (S Q).2 * K (e.1, Q) * K (Q, e.2)) ≤
        wholePeriodInteractingFieldKernel A v (l + l) w (E e).1 *
          staticFieldCenteredFreeTest B l w f (E e).2 := by
  intro K A B E S
  let J := wholePeriodInteractingFieldKernel A v l w
  let P := wholePeriodFreeFieldKernel B l w
  have hJ : Measurable J := measurable_wholePeriodInteractingFieldKernel A v hw l
  have hP : Measurable P := measurable_bridgeEndpointKernel B l (measurable_wholePeriodFieldWeight B l hw)
  have hProj : Measure.QuasiMeasurePreserving (fun e : LabelledEndpoints b ↦ (E e).1) (EndpointVolume b)
      (EndpointVolume A) := Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_splitLoopEndpoints b split).quasiMeasurePreserving
  have hBath := hProj.ae (wholePeriodInteractingFieldKernel_add_ae A v hl hl hw hC)
  filter_upwards [hBath] with e he
  change wholePeriodInteractingFieldKernel A v (l + l) w (E e).1 =
    ∫⁻ Q, J ((E e).1.1, Q) * J (Q, (E e).1.2) at he
  let F (q : Configuration A) := J ((E e).1.1, q) * J (q, (E e).1.2)
  let G (q : Configuration B) := f q * P ((E e).2.1, q) * P (q, (E e).2.2)
  have hF : Measurable F := (hJ.comp (measurable_const.prodMk measurable_id)).mul
    (hJ.comp (measurable_id.prodMk measurable_const))
  have hG : Measurable G := (hf.mul (hP.comp (measurable_const.prodMk measurable_id))).mul
    (hP.comp (measurable_id.prodMk measurable_const))
  calc
    _ ≤ ∫⁻ Q, F (S Q).1 * G (S Q).2 := by
      apply lintegral_mono
      intro Q
      have h₁ := wholePeriod_interactingFieldKernel_le_split b v hl.le split hw hC (e.1, Q)
      have h₂ := wholePeriod_interactingFieldKernel_le_split b v hl.le split hw hC (Q, e.2)
      change K (e.1, Q) ≤ J ((E e).1.1, (S Q).1) * P ((E e).2.1, (S Q).2) at h₁
      change K (Q, e.2) ≤ J ((S Q).1, (E e).1.2) * P ((S Q).2, (E e).2.2) at h₂
      exact (mul_le_mul' (mul_le_mul' le_rfl h₁) h₂).trans_eq (by unfold F G; ac_rfl)
    _ = ∫⁻ p : Configuration A × Configuration B, F p.1 * G p.2
        ∂(volume : Measure (Configuration A)).prod volume :=
      (measurePreserving_splitCycleConfiguration b split).lintegral_comp
        ((hF.comp measurable_fst).mul (hG.comp measurable_snd))
    _ = _ := by
      rw [lintegral_prod_mul hF.aemeasurable hG.aemeasurable, he]
      rfl

/-- The normalized tilted law on actual marked cut coordinates is bounded
by the physical full/bath kernel pairing with the two free marked bridges. -/
theorem lintegral_canonicalStaticFieldTiltedCut_le_markedSubperiod
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m k : ℕ} (split : Fin m ⊕ Fin k ≃ Fin b.particles) {l : ℝ}
    (hl : 0 < l) (hShort : l < T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) {f : Configuration (b.withParticles k) → ℝ≥0∞} (hf : Measurable f) :
    let A := b.withParticles m
    let B := b.withParticles k
    let E := splitLoopEndpoints b split
    let S := splitCycleConfiguration b split
    let Y := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    (∫⁻ p, f (S p.2.1.1).2 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
      (Y⁻¹ * ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          wholePeriodInteractingFieldKernel A v (l + l) w (E e).1 *
            staticFieldCenteredFreeTest B l w f (E e).2 *
              wholePeriodInteractingFieldKernel b v (T.val⁻¹ - 2 * l) w
                (e.1, relabelConfiguration b σ e.2) ∂EndpointVolume b := by
  intro A B E S Y
  have hTest : Measurable (fun Q ↦ f (S Q).2) := hf.comp (measurable_snd.comp S.measurable)
  rw [lintegral_canonicalStaticFieldTiltedCut_eq_centeredSubperiod b v T hZ hw hC hl hShort hTest]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro σ _
  apply lintegral_mono_ae
  filter_upwards [staticFieldCenteredCut_le_bath_mul_marked_ae b v split hl hw hC hf] with e he
  exact mul_le_mul' he le_rfl

end
end BoseEinstein

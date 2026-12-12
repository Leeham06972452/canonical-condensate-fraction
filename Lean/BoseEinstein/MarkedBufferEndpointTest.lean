import BoseEinstein.HardSphereBathBufferIntegral
import BoseEinstein.MarkedBufferCoordinates

/-!
# The complex endpoint test for the marked buffer kernel
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The complementary bosonic kernel is tested against the bath heat
kernel and one free heat wave at each marked endpoint. -/
def markedBufferTest (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h r : ℝ) (q : LabelledEndpoints (b.withParticles k))
    (p : LabelledEndpoints b) : ℂ :=
  let E := splitLoopEndpoints b e p
  let A := b.withParticles m
  let B := b.withParticles k
  (interactionKernel A (.hardSphere a) r E.1 : ℂ) *
    (freeMarkedHeatWave B h q.1 E.2.1 * freeMarkedHeatWave B h q.2 E.2.2)

set_option maxHeartbeats 760000 in
theorem measurable_markedBufferTest (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h r : ℝ) (q : LabelledEndpoints (b.withParticles k)) :
    Measurable (markedBufferTest b e a h r q) := by
  let E := splitLoopEndpoints b e
  let A := b.withParticles m
  let B := b.withParticles k
  let K (p : LabelledEndpoints A) := (interactionKernel A (.hardSphere a) r p : ℂ)
  let W (p : LabelledEndpoints B) := freeMarkedHeatWave B h p.1 p.2
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp
    (measurable_interactionKernel A (.hardSphere a) r)
  have hQ : Measurable W := measurable_freeMarkedHeatWave B h
  have hE : Measurable (fun p : LabelledEndpoints b ↦ (E p).1) := E.measurable.fst
  have h₁ : Measurable (fun p : LabelledEndpoints b ↦ (q.1, (E p).2.1)) :=
    measurable_const.prodMk E.measurable.snd.fst
  have h₂ : Measurable (fun p : LabelledEndpoints b ↦ (q.2, (E p).2.2)) :=
    measurable_const.prodMk E.measurable.snd.snd
  change Measurable (fun p : LabelledEndpoints b ↦ K (E p).1 * (W (q.1, (E p).2.1) * W (q.2, (E p).2.2)))
  exact (hK.comp hE).mul ((hQ.comp h₁).mul (hQ.comp h₂))

theorem markedBufferTest_bounded (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (q : LabelledEndpoints (b.withParticles k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖markedBufferTest b e a h r q p‖ ≤ C := by
  let A := b.withParticles m
  let B := b.withParticles k
  obtain ⟨K, hK, hKB⟩ := interactionKernel_bounded A (.hardSphere a) hr
  obtain ⟨M, hM, hMB⟩ := freeMarkedHeatWave_bounded B hh
  refine ⟨K * (M * M), by positivity, fun p ↦ ?_⟩
  unfold markedBufferTest
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg A (.hardSphere a) r _)]
  exact mul_le_mul (hKB _) (mul_le_mul (hMB _ _) (hMB _ _) (norm_nonneg _) hM)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK

private theorem markedBufferIntegrand_ne_top (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (c : ℝ) (q : LabelledEndpoints (b.withParticles k))
    (p : LabelledEndpoints b) :
    hardSphereBridgeKernel (b.withParticles m) a r (splitLoopEndpoints b e p).1 *
      markedBufferEndpointWeight b e a h c q p ≠ ∞ := by
  let A := b.withParticles m
  let B := b.withParticles k
  obtain ⟨M, hM, hMK⟩ := bridgeEndpointKernel_bounded A hr (interactionPathWeight_le_one A (.hardSphere a) hr.le)
  obtain ⟨N, hN, hNK⟩ := bridgeEndpointKernel_bounded B hh (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  have hA := ne_top_of_le_ne_top hM (hMK (splitLoopEndpoints b e p).1)
  have hB (p : LabelledEndpoints B) := ne_top_of_le_ne_top hN (hNK p)
  unfold markedBufferEndpointWeight
  exact ENNReal.mul_ne_top hA
    (ENNReal.mul_ne_top (hB _) (ENNReal.mul_ne_top (hB _) ENNReal.ofReal_ne_top))

private theorem markedBufferIntegrand_toComplex (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h r c : ℝ)
    (q : LabelledEndpoints (b.withParticles k)) (p : LabelledEndpoints b) :
    ((hardSphereBridgeKernel (b.withParticles m) a r (splitLoopEndpoints b e p).1 *
      markedBufferEndpointWeight b e a h c q p).toReal : ℂ) =
      (symmetrizedHeatKernel b (.hardSphere a) c p : ℂ) * markedBufferTest b e a h r q p := by
  unfold markedBufferEndpointWeight markedBufferTest
  simp only [freeMarkedHeatWave_eq_endpointKernel, interactionKernel, hardSphereBridgeKernel,
    ENNReal.toReal_mul, Complex.ofReal_mul,
    ENNReal.toReal_ofReal (symmetrizedHeatKernel_nonneg b (.hardSphere a) c p)]
  ac_rfl

set_option maxHeartbeats 900000 in
/-- The integrated marked kernel is finite and is the real value of the
complex endpoint test against the complementary bosonic kernel. -/
theorem hardSphereMarkedBufferKernel_ne_top_and_toComplex (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) {h t c : ℝ}
    (hh : 0 < h) (ht : 0 < t) (hc : 0 < c) (q : LabelledEndpoints (b.withParticles k)) :
    hardSphereMarkedBufferKernel b e a h t c q ≠ ∞ ∧
      ((hardSphereMarkedBufferKernel b e a h t c q).toReal : ℂ) =
        ∫ p, (symmetrizedHeatKernel b (.hardSphere a) c p : ℂ) *
          markedBufferTest b e a h (h + (t + h)) q p ∂EndpointVolume b := by
  let r := h + (t + h)
  have hr : 0 < r := add_pos hh (add_pos ht hh)
  let μ := EndpointVolume b
  let G (p : LabelledEndpoints b) := hardSphereBridgeKernel (b.withParticles m) a r
    (splitLoopEndpoints b e p).1 * markedBufferEndpointWeight b e a h c q p
  have hG : Measurable G :=
    ((measurable_hardSphereBridgeKernel (b.withParticles m) a r).comp (splitLoopEndpoints b e).measurable.fst).mul
      (measurable_markedBufferEndpointWeight_right b e a h c q)
  have hFin (p : LabelledEndpoints b) : G p ≠ ∞ := markedBufferIntegrand_ne_top b e a hh hr c q p
  obtain ⟨C, hC, hTB⟩ := markedBufferTest_bounded b e a hh hr q
  obtain ⟨M, hM, hSB⟩ := symmetrizedHeatKernel_bounded b (.hardSphere a) hc
  have hB (p : LabelledEndpoints b) : (G p).toReal ≤ M * C := by
    rw [← Real.norm_of_nonneg (ENNReal.toReal_nonneg (a := G p)), ← Complex.norm_real,
      markedBufferIntegrand_toComplex b e a h r c q p, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (symmetrizedHeatKernel_nonneg b (.hardSphere a) c p)]
    exact mul_le_mul (hSB p) (hTB p) (norm_nonneg _) hM
  have hI : Integrable (fun p ↦ (G p).toReal) μ := by
    apply (integrable_const (M * C)).mono' hG.ennreal_toReal.aestronglyMeasurable
    exact Eventually.of_forall (fun p ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hB p)
  change (∫⁻ p, G p ∂μ) ≠ ∞ ∧ _
  constructor
  · exact (integrable_toReal_iff hG.aemeasurable (Eventually.of_forall hFin)).mp hI
  · change (((∫⁻ p, G p ∂μ).toReal : ℝ) : ℂ) = _
    rw [← integral_toReal hG.aemeasurable (Eventually.of_forall fun p ↦ (hFin p).lt_top),
      ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall (markedBufferIntegrand_toComplex b e a h r c q)

end
end BoseEinstein

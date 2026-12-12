import BoseEinstein.HardSphereMarkedBuffers
import BoseEinstein.LoopSplit

/-!
# Integrating the bath paths across the two buffers
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem measurable_hardSphereBridgeKernel (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) :
    Measurable (hardSphereBridgeKernel b a t) :=
  measurable_bridgeEndpointKernel b t (measurable_interactionPathWeight b (.hardSphere a) t)

private def hardSphereBathBufferIntegral (b : Box) (a : {a : ℝ // 0 < a}) (h t : ℝ)
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  ∫⁻ ω, interactionPathWeight b (.hardSphere a) t ω *
    (hardSphereBridgeKernel b a h (ω 0, p.1) * hardSphereBridgeKernel b a h (ω 1, p.2))
    ∂freePathLaw b.particles b.side t

set_option maxHeartbeats 1050000 in
private theorem hardSphereBathBufferIntegral_eq_ae (b : Box) (a : {a : ℝ // 0 < a}) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    hardSphereBathBufferIntegral b a h t =ᵐ[EndpointVolume b] hardSphereBridgeKernel b a (h + (t + h)) := by
  let μ : Measure (Configuration b) := volume
  let K := hardSphereBridgeKernel b a h
  let J := hardSphereBridgeKernel b a t
  have hK := measurable_hardSphereBridgeKernel b a h
  have hJ := measurable_hardSphereBridgeKernel b a t
  have hS := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
    (Measure.ae_ae_of_ae_prod (hardSphereBridgeKernel_symmetric_ae b a hh))
  filter_upwards [hardSphereBridgeKernel_add_three_ae b a hh ht, hS] with p hp hpS
  let f (q : LabelledEndpoints b) := K (q.1, p.1) * K (q.2, p.2)
  have hf : Measurable f := (hK.comp (measurable_fst.prodMk measurable_const)).mul
    (hK.comp (measurable_snd.prodMk measurable_const))
  have hfJ : Measurable (fun q : LabelledEndpoints b ↦ J q * f q) := hJ.mul hf
  calc
    _ = ∫⁻ q, J q * f q ∂EndpointVolume b :=
      lintegral_freePath_weightedEndpoints b ht (measurable_interactionPathWeight b (.hardSphere a) t) hf
    _ = ∫⁻ X, ∫⁻ Y, J (X, Y) * f (X, Y) ∂μ ∂μ := lintegral_prod _ hfJ.aemeasurable
    _ = _ := by
      rw [hp]
      apply lintegral_congr_ae
      filter_upwards [hpS] with X hX
      apply lintegral_congr
      intro Y
      change K (p.1, X) = K (X, p.1) at hX
      change J (X, Y) * (K (X, p.1) * K (Y, p.2)) = K (p.1, X) * (J (X, Y) * K (Y, p.2))
      rw [hX]
      ac_rfl

/-- The marked free heat densities and the complementary bosonic kernel
at the outer endpoints of the buffers. -/
def markedBufferEndpointWeight (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h c : ℝ) (q : LabelledEndpoints (b.withParticles k))
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  let r := (splitLoopEndpoints b e p).2
  let K := bridgeEndpointKernel (b.withParticles k) h (fun _ ↦ 1)
  K (q.1, r.1) * (K (q.2, r.2) * ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) c p))

theorem measurable_markedBufferEndpointWeight (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h c : ℝ) :
    Measurable (fun p : LabelledEndpoints (b.withParticles k) × LabelledEndpoints b ↦
      markedBufferEndpointWeight b e a h c p.1 p.2) := by
  let F := splitLoopEndpoints b e
  have hK := measurable_bridgeEndpointKernel (b.withParticles k) h (w := fun _ ↦ 1) measurable_const
  have hF := (F.measurable.comp
    (measurable_snd : Measurable (Prod.snd : LabelledEndpoints (b.withParticles k) × LabelledEndpoints b →
      LabelledEndpoints b))).snd
  have h₁ := hK.comp (measurable_fst.fst.prodMk hF.fst)
  have h₂ := hK.comp (measurable_fst.snd.prodMk hF.snd)
  have hS : Measurable (fun p : LabelledEndpoints (b.withParticles k) × LabelledEndpoints b ↦
      ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) c p.2)) :=
    (measurable_symmetrizedHeatKernel b (.hardSphere a) c).ennreal_ofReal.comp measurable_snd
  exact h₁.mul (h₂.mul hS)

set_option maxHeartbeats 600000 in
theorem measurable_markedBufferEndpointWeight_right (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h c : ℝ)
    (q : LabelledEndpoints (b.withParticles k)) :
    Measurable (markedBufferEndpointWeight b e a h c q) := by
  let W (p : LabelledEndpoints (b.withParticles k) × LabelledEndpoints b) :=
    markedBufferEndpointWeight b e a h c p.1 p.2
  have hW : Measurable W := measurable_markedBufferEndpointWeight b e a h c
  have hP : Measurable (fun p : LabelledEndpoints b ↦ (q, p)) := measurable_const.prodMk measurable_id
  change Measurable (W ∘ (fun p : LabelledEndpoints b ↦ (q, p)))
  exact hW.comp hP

/-- The kernel after integrating the bath trajectories over the
three-quarter-period interval. -/
def hardSphereMarkedBufferKernel (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h t c : ℝ)
    (q : LabelledEndpoints (b.withParticles k)) : ℝ≥0∞ :=
  ∫⁻ p, hardSphereBridgeKernel (b.withParticles m) a (h + (t + h)) (splitLoopEndpoints b e p).1 *
    markedBufferEndpointWeight b e a h c q p ∂EndpointVolume b

theorem measurable_hardSphereMarkedBufferKernel (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h t c : ℝ) :
    Measurable (hardSphereMarkedBufferKernel b e a h t c) := by
  have hK : Measurable (fun p : LabelledEndpoints (b.withParticles k) × LabelledEndpoints b ↦
      hardSphereBridgeKernel (b.withParticles m) a (h + (t + h)) (splitLoopEndpoints b e p.2).1) :=
    (measurable_hardSphereBridgeKernel (b.withParticles m) a (h + (t + h))).comp
      ((splitLoopEndpoints b e).measurable.fst.comp measurable_snd)
  exact (hK.mul (measurable_markedBufferEndpointWeight b e a h c)).lintegral_prod_right'

private theorem lintegral_weighted_prod_swap {Ω P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace P] (μ : Measure Ω) (ν : Measure P) [SFinite μ] [SFinite ν]
    {w : Ω → ℝ≥0∞} {W : P → ℝ≥0∞} {F : Ω × P → ℝ≥0∞}
    (hw : Measurable w) (hW : Measurable W) (hF : Measurable F) :
    (∫⁻ ω, w ω * ∫⁻ p, F (ω, p) * W p ∂ν ∂μ) =
      ∫⁻ p, (∫⁻ ω, w ω * F (ω, p) ∂μ) * W p ∂ν := by
  let G (r : Ω × P) := w r.1 * (F r * W r.2)
  have hG : Measurable G := (hw.comp measurable_fst).mul (hF.mul (hW.comp measurable_snd))
  calc
    _ = ∫⁻ ω, ∫⁻ p, G (ω, p) ∂ν ∂μ := by
      apply lintegral_congr
      intro ω
      exact (lintegral_const_mul (w ω) ((hF.comp (measurable_const.prodMk measurable_id)).mul hW)).symm
    _ = ∫⁻ p, ∫⁻ ω, G (ω, p) ∂μ ∂ν := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro p
      simp only [G, ← mul_assoc]
      exact lintegral_mul_const (W p) (hw.mul (hF.comp (measurable_id.prodMk measurable_const)))

private theorem lintegral_weighted_prod_of_ae {Ω P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace P] (μ : Measure Ω) (ν : Measure P) [SFinite μ] [SFinite ν]
    {w : Ω → ℝ≥0∞} {W H : P → ℝ≥0∞} {F : Ω × P → ℝ≥0∞}
    (hw : Measurable w) (hW : Measurable W) (hF : Measurable F)
    (h : ∀ᵐ p ∂ν, (∫⁻ ω, w ω * F (ω, p) ∂μ) = H p) :
    (∫⁻ ω, w ω * ∫⁻ p, F (ω, p) * W p ∂ν ∂μ) = ∫⁻ p, H p * W p ∂ν := by
  rw [lintegral_weighted_prod_swap μ ν hw hW hF]
  exact lintegral_congr_ae (h.mono fun p hp ↦ congrArg (· * W p) hp)

private def bathBufferEndpointProduct (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) (h : ℝ) (p : ConfigurationPath m b.side × LabelledEndpoints b) : ℝ≥0∞ :=
  let E := splitLoopEndpoints b e p.2
  let K := hardSphereBridgeKernel (b.withParticles m) a h
  K (p.1 0, E.1.1) * K (p.1 1, E.1.2)

private theorem measurable_bathBufferEndpointProduct (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h : ℝ) :
    Measurable (bathBufferEndpointProduct b e a h) := by
  let Ω := ConfigurationPath m b.side
  have hK := measurable_hardSphereBridgeKernel (b.withParticles m) a h
  have hE := (splitLoopEndpoints b e).measurable.fst.comp
    (measurable_snd : Measurable (Prod.snd : Ω × LabelledEndpoints b → LabelledEndpoints b))
  have h₀ : Measurable (fun p : Ω × LabelledEndpoints b ↦ p.1 0) :=
    (continuous_eval_const (0 : Time)).measurable.comp measurable_fst
  have h₁ : Measurable (fun p : Ω × LabelledEndpoints b ↦ p.1 1) :=
    (continuous_eval_const (1 : Time)).measurable.comp measurable_fst
  exact (hK.comp (h₀.prodMk hE.fst)).mul (hK.comp (h₁.prodMk hE.snd))

private theorem splitBathBufferIntegral_eq_ae (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (a : {a : ℝ // 0 < a}) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    ∀ᵐ p ∂EndpointVolume b,
      hardSphereBathBufferIntegral (b.withParticles m) a h t (splitLoopEndpoints b e p).1 =
        hardSphereBridgeKernel (b.withParticles m) a (h + (t + h)) (splitLoopEndpoints b e p).1 := by
  let A := b.withParticles m
  let B := b.withParticles k
  have hQ : Measure.QuasiMeasurePreserving (fun p ↦ (splitLoopEndpoints b e p).1)
      (EndpointVolume b) (EndpointVolume A) :=
    (Measure.quasiMeasurePreserving_fst (μ := EndpointVolume A) (ν := EndpointVolume B)).comp
      (measurePreserving_splitLoopEndpoints b e).quasiMeasurePreserving
  exact hQ.ae (hardSphereBathBufferIntegral_eq_ae A a hh ht)

set_option maxHeartbeats 650000 in
private theorem lintegral_bathBufferEndpointProduct (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) (c : ℝ) (q : LabelledEndpoints (b.withParticles k)) :
    let A := b.withParticles m
    (∫⁻ ω : ConfigurationPath m b.side, interactionPathWeight A (.hardSphere a) t ω *
      (∫⁻ p : LabelledEndpoints b, bathBufferEndpointProduct b e a h (ω, p) *
        markedBufferEndpointWeight b e a h c q p ∂EndpointVolume b)
        ∂freePathLaw m b.side t) =
      hardSphereMarkedBufferKernel b e a h t c q := by
  intro A
  let μ := freePathLaw m b.side t
  let ν := EndpointVolume b
  let _ : IsFiniteMeasure μ := by unfold μ freePathLaw; infer_instance
  let w := interactionPathWeight A (.hardSphere a) t
  let W := markedBufferEndpointWeight b e a h c q
  let F := bathBufferEndpointProduct b e a h
  have hW : Measurable W := measurable_markedBufferEndpointWeight_right b e a h c q
  let H (p : LabelledEndpoints b) := hardSphereBridgeKernel A a (h + (t + h)) (splitLoopEndpoints b e p).1
  have hAE : ∀ᵐ p ∂ν, (∫⁻ ω : ConfigurationPath m b.side, w ω * F (ω, p) ∂μ) = H p :=
    splitBathBufferIntegral_eq_ae b e a hh ht
  change (∫⁻ ω : ConfigurationPath m b.side, w ω * (∫⁻ p : LabelledEndpoints b, F (ω, p) * W p ∂ν) ∂μ) =
    ∫⁻ p : LabelledEndpoints b, H p * W p ∂ν
  exact lintegral_weighted_prod_of_ae μ ν (w := w) (W := W) (H := H) (F := F)
    (measurable_interactionPathWeight A (.hardSphere a) t) hW (measurable_bathBufferEndpointProduct b e a h) hAE

/-- Integrating the killed bath path joins its three time slices
while retaining the free heat densities on the marked endpoints. -/
theorem lintegral_hardSphereBathPath_eq_markedBufferKernel (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) (c : ℝ) (q : LabelledEndpoints (b.withParticles k)) :
    let A := b.withParticles m
    let E := splitLoopEndpoints b e
    let K := hardSphereBridgeKernel A a h
    (∫⁻ ω : ConfigurationPath m b.side, interactionPathWeight A (.hardSphere a) t ω *
      (∫⁻ p : LabelledEndpoints b, K (ω 0, (E p).1.1) *
        (K (ω 1, (E p).1.2) * markedBufferEndpointWeight b e a h c q p) ∂EndpointVolume b)
        ∂freePathLaw m b.side t) =
      hardSphereMarkedBufferKernel b e a h t c q := by
  intro A E K
  calc
    _ = ∫⁻ ω : ConfigurationPath m b.side, interactionPathWeight A (.hardSphere a) t ω *
        (∫⁻ p : LabelledEndpoints b, bathBufferEndpointProduct b e a h (ω, p) *
          markedBufferEndpointWeight b e a h c q p ∂EndpointVolume b) ∂freePathLaw m b.side t := by
      apply lintegral_congr
      intro ω
      congr 1
      apply lintegral_congr
      intro p
      exact (mul_assoc (K (ω 0, (E p).1.1)) (K (ω 1, (E p).1.2)) _).symm
    _ = _ := lintegral_bathBufferEndpointProduct b e a hh ht c q

end
end BoseEinstein

import BoseEinstein.HardSphereBathBufferIntegral
import OAI.Analysis.HardSphere.Geometry.JoinConfiguration

/-!
# A canonical factorial path bound by the marked buffer kernel
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem measurable_bathOnlyBridgeKernel (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h : ℝ) :
    Measurable (bathOnlyBridgeKernel b e a h) := by
  have hE := (splitLoopEndpoints b e).measurable
  have hA := measurable_hardSphereBridgeKernel (b.withParticles m) a h
  have hB := measurable_bridgeEndpointKernel (b.withParticles k) h (w := fun _ ↦ 1) measurable_const
  have h₁ : Measurable (restrictEndpoints b (fun i ↦ e (.inl i))) := by
    simpa only [splitLoopEndpoints_fst] using hE.fst
  have h₂ : Measurable (restrictEndpoints b (fun j ↦ e (.inr j))) := by
    simpa only [splitLoopEndpoints_snd] using hE.snd
  exact (hA.comp h₁).mul (hB.comp h₂)

private def bathOnlyBufferedPathWeight (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h t c : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  let A := b.withParticles m
  let K := bathOnlyBridgeKernel b e a h
  interactionPathWeight A (.hardSphere a) t (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) *
    ∫⁻ p, K (ω 0, p.1) * (K (ω 1, p.2) * ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) c p))
      ∂EndpointVolume b

private theorem measurable_bathOnlyBufferedPathWeight (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (h t c : ℝ) :
    Measurable (bathOnlyBufferedPathWeight b e a h t c) := by
  let Ω := ConfigurationPath b.particles b.side
  let K := bathOnlyBridgeKernel b e a h
  have hK := measurable_bathOnlyBridgeKernel b e a h
  have hS := (measurable_symmetrizedHeatKernel b (.hardSphere a) c).ennreal_ofReal
  have h₀ : Measurable (fun r : Ω × LabelledEndpoints b ↦ (r.1 0, r.2.1)) :=
    ((continuous_eval_const (0 : Time)).measurable.comp measurable_fst).prodMk measurable_snd.fst
  have h₁ : Measurable (fun r : Ω × LabelledEndpoints b ↦ (r.1 1, r.2.2)) :=
    ((continuous_eval_const (1 : Time)).measurable.comp measurable_fst).prodMk measurable_snd.snd
  have h : Measurable (fun ω : Ω ↦
      ∫⁻ p, K (ω 0, p.1) * (K (ω 1, p.2) * ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) c p))
        ∂EndpointVolume b) :=
    ((hK.comp h₀).mul ((hK.comp h₁).mul (hS.comp measurable_snd))).lintegral_prod_right'
  exact ((measurable_interactionPathWeight (b.withParticles m) (.hardSphere a) t).comp
    (continuous_restrictConfigurationPath b (fun i ↦ e (.inl i))).measurable).mul h

set_option maxHeartbeats 900000 in
private theorem canonicalHalfDensity_le_bathWeight_ae (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) :
    let t := T.val⁻¹ / 2
    let h := T.val⁻¹ / 8
    let c := T.val⁻¹ / 4
    canonicalHalfPathDensity b (.hardSphere a) T ≤ᵐ[freePathLaw b.particles b.side t]
      fun ω ↦ (ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
        bathOnlyBufferedPathWeight b e a h t c ω := by
  intro t h c
  filter_upwards [canonicalHalfPathDensity_le_bathOnlyBuffers_ae b e a T] with ω hω
  let K := bathOnlyBridgeKernel b e a h
  let S := symmetrizedHeatKernel b (.hardSphere a) c
  let F (p : LabelledEndpoints b) := K (ω 0, p.1) * (K (ω 1, p.2) * ENNReal.ofReal (S p))
  have hK := measurable_bathOnlyBridgeKernel b e a h
  have hS := (measurable_symmetrizedHeatKernel b (.hardSphere a) c).ennreal_ofReal
  have hF : Measurable F := (hK.comp (measurable_const.prodMk measurable_fst)).mul
    ((hK.comp (measurable_const.prodMk measurable_snd)).mul hS)
  unfold bathOnlyBufferedPathWeight
  change _ ≤ _ * (_ * ∫⁻ p, F p ∂EndpointVolume b)
  rw [lintegral_prod F hF.aemeasurable]
  exact hω

set_option maxHeartbeats 1550000 in
private theorem lintegral_bathOnlyBufferedPath_test (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (c : ℝ)
    {f : ConfigurationPath k b.side → ℝ≥0∞} (hf : Measurable f) :
    let B := b.withParticles (m + k)
    let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
    (∫⁻ ω, bathOnlyBufferedPathWeight B e a h t c ω *
      f (restrictConfigurationPath B (fun j ↦ e (.inr j)) ω) ∂freePathLaw B.particles B.side t) =
      ∫⁻ η, hardSphereMarkedBufferKernel B e a h t c (pathEndpoints (b.withParticles k) η) *
        f η ∂freePathLaw k b.side t := by
  intro B e
  let A := b.withParticles m
  let C := b.withParticles k
  let Ω := ConfigurationPath m b.side
  let Η := ConfigurationPath k b.side
  let μ := freePathLaw m b.side t
  let ν := freePathLaw k b.side t
  let _ : IsFiniteMeasure μ := by unfold μ freePathLaw; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν freePathLaw; infer_instance
  let I (i : Fin m) := e (.inl i)
  let J (j : Fin k) := e (.inr j)
  let E := splitLoopEndpoints B e
  let F := joinConfigurationPath m k b.side
  let d := bathOnlyBufferedPathWeight B e a h t c
  let G (ω : ConfigurationPath B.particles B.side) := d ω * f (restrictConfigurationPath B J ω)
  have hd := measurable_bathOnlyBufferedPathWeight B e a h t c
  have hG : Measurable G := hd.mul (hf.comp (continuous_restrictConfigurationPath B J).measurable)
  have hP : MeasurePreserving F (μ.prod ν) (freePathLaw B.particles B.side t) :=
    joinConfigurationPath_preserving m k b.side t
  have hA (r : Ω × Η) : restrictConfigurationPath B I (F r) = r.1 := by
    apply ContinuousMap.ext
    intro s
    funext i
    change Fin.addCases (r.1 s) (r.2 s) (Fin.castAdd k i) = r.1 s i
    exact Fin.addCases_left i
  have hC (r : Ω × Η) : restrictConfigurationPath B J (F r) = r.2 := by
    apply ContinuousMap.ext
    intro s
    funext j
    change Fin.addCases (r.1 s) (r.2 s) (Fin.natAdd m j) = r.2 s j
    exact Fin.addCases_right j
  have hFactor (r : Ω × Η) (p : LabelledEndpoints B) :
      bathOnlyBridgeKernel B e a h ((F r) 0, p.1) *
        (bathOnlyBridgeKernel B e a h ((F r) 1, p.2) *
          ENNReal.ofReal (symmetrizedHeatKernel B (.hardSphere a) c p)) =
      hardSphereBridgeKernel A a h (r.1 0, (E p).1.1) *
        (hardSphereBridgeKernel A a h (r.1 1, (E p).1.2) *
          markedBufferEndpointWeight B e a h c (pathEndpoints C r.2) p) := by
    have h₁ (s : Time) : restrictConfiguration B (fun i ↦ e (.inl i)) (F r s) = r.1 s :=
      congrArg (fun ω : Ω ↦ ω s) (hA r)
    have h₂ (s : Time) : restrictConfiguration B (fun j ↦ e (.inr j)) (F r s) = r.2 s :=
      congrArg (fun ω : Η ↦ ω s) (hC r)
    simp only [bathOnlyBridgeKernel, markedBufferEndpointWeight, E, splitLoopEndpoints_fst,
      splitLoopEndpoints_snd, restrictEndpoints, pathEndpoints, h₁, h₂]
    ac_rfl
  calc
    _ = ∫⁻ r, G (F r) ∂μ.prod ν := (hP.lintegral_comp hG).symm
    _ = ∫⁻ η, ∫⁻ ω, G (F (ω, η)) ∂μ ∂ν :=
      lintegral_prod_symm' (G ∘ F) (hG.comp hP.measurable)
    _ = _ := by
      apply lintegral_congr
      intro η
      let W (ω : Ω) := d (F (ω, η))
      have hPair : Measurable (fun ω : Ω ↦ (ω, η)) := measurable_id.prodMk measurable_const
      have hW : Measurable W := (hd.comp hP.measurable).comp hPair
      have hGη (ω : Ω) : G (F (ω, η)) = W ω * f η := by
        dsimp only [G, W]
        rw [hC]
      have hInt : (∫⁻ ω : Ω, G (F (ω, η)) ∂μ) = (∫⁻ ω : Ω, W ω ∂μ) * f η :=
        (lintegral_congr hGη).trans (lintegral_mul_const (f η) hW)
      rw [hInt]
      congr 1
      calc
        _ = ∫⁻ ω : Ω, interactionPathWeight A (.hardSphere a) t ω *
            (∫⁻ p : LabelledEndpoints B, hardSphereBridgeKernel A a h (ω 0, (E p).1.1) *
              (hardSphereBridgeKernel A a h (ω 1, (E p).1.2) *
                markedBufferEndpointWeight B e a h c (pathEndpoints C η) p)
              ∂EndpointVolume B) ∂μ := by
          apply lintegral_congr
          intro ω
          let K := bathOnlyBridgeKernel B e a h
          change interactionPathWeight A (.hardSphere a) t (restrictConfigurationPath B I (F (ω, η))) *
            (∫⁻ p : LabelledEndpoints B, K ((F (ω, η)) 0, p.1) *
              (K ((F (ω, η)) 1, p.2) *
                ENNReal.ofReal (symmetrizedHeatKernel B (.hardSphere a) c p)) ∂EndpointVolume B) = _
          rw [hA]
          congr 1
          exact lintegral_congr (hFactor (ω, η))
        _ = _ := lintegral_hardSphereBathPath_eq_markedBufferKernel B e a hh ht c (pathEndpoints C η)

set_option maxHeartbeats 1300000 in
/-- The physical factorial measure of marked half paths is bounded by the
free path law integrated against the marked buffer kernel. -/
theorem lintegral_canonicalHalfFactorialPathMeasure_le_markedBufferKernel
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {f : ConfigurationPath k b.side → ℝ≥0∞} (hf : Measurable f) :
    let B := b.withParticles (m + k)
    let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
    let t := T.val⁻¹ / 2
    let h := T.val⁻¹ / 8
    let c := T.val⁻¹ / 4
    let q := (B.particles.descFactorial k : ℝ≥0∞) * (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹
    (∫⁻ η, f η ∂canonicalHalfFactorialPathMeasure B (.hardSphere a) T k) ≤
      q * ∫⁻ η, hardSphereMarkedBufferKernel B e a h t c (pathEndpoints (b.withParticles k) η) *
        f η ∂freePathLaw k b.side t := by
  intro B e t h c q
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hh : 0 < h := div_pos (inv_pos.mpr T.property) (by norm_num)
  let J : Fin k ↪ Fin B.particles := ⟨fun j ↦ e (.inr j), e.injective.comp Sum.inr_injective⟩
  let μ := freePathLaw B.particles B.side t
  let v := Interaction.hardSphere a
  let z := (ENNReal.ofReal (interactionPartitionFunction B v T))⁻¹
  let n := (B.particles.descFactorial k : ℝ≥0∞)
  let d := canonicalHalfPathDensity B v T
  let D := bathOnlyBufferedPathWeight B e a h t c
  let R := restrictConfigurationPath B J
  let g := f ∘ R
  let G (ω : ConfigurationPath B.particles B.side) := D ω * g ω
  have hR := (continuous_restrictConfigurationPath B J).measurable
  have hg : Measurable g := hf.comp hR
  have hd : Measurable d := ((measurable_interactionPathWeight B v t).mul
    ((measurable_symmetrizedHeatKernel B v t).ennreal_ofReal.comp (measurable_pathEndpoints B))).const_mul _
  have hG : Measurable G := (measurable_bathOnlyBufferedPathWeight B e a h t c).mul hg
  have hBound := canonicalHalfDensity_le_bathWeight_ae B e a T
  rw [canonicalHalfFactorialPathMeasure_eq_descFactorial_smul B v T J, lintegral_smul_measure,
    lintegral_map hf hR, canonicalHalfPathMeasure_eq_withDensity B v T]
  change n * (∫⁻ ω, g ω ∂μ.withDensity d) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
  calc
    _ ≤ n * ∫⁻ ω, z * G ω ∂μ := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [hBound] with ω hω
      change d ω ≤ z * D ω at hω
      change d ω * g ω ≤ z * (D ω * g ω)
      simpa only [mul_assoc] using mul_le_mul' hω (le_rfl (a := g ω))
    _ = (n * z) * ∫⁻ ω, G ω ∂μ := by rw [lintegral_const_mul z hG, mul_assoc]
    _ = _ := by
      congr 1
      exact lintegral_bathOnlyBufferedPath_test b m k a hh ht c hf

end
end BoseEinstein

import BoseEinstein.MarkedBufferEndpointTest
import BoseEinstein.MarkedHeatAnnihilationProduct
import BoseEinstein.HardSphereEigenvectorRepresentatives

/-!
# Integrating a pair of eigenvector waves over the marked coordinates
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

private theorem integral_bounded_split_waves {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : X × X → ℂ} {f g : X × Z → ℂ} {C R S : ℝ}
    (hK : Measurable K) (hf : Measurable f) (hg : Measurable g)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hKB : ∀ p, ‖K p‖ ≤ C) (hfB : ∀ p, ‖f p‖ ≤ R) (hgB : ∀ p, ‖g p‖ ≤ S) :
    (∫ r : (X × X) × (Z × Z), K r.1 *
        (conj (f (r.1.1, r.2.1)) * g (r.1.2, r.2.2)) ∂(μ.prod μ).prod (ν.prod ν)) =
      ∫ p : X × X, K p *
        (conj (∫ z, f (p.1, z) ∂ν) * (∫ z, g (p.2, z) ∂ν)) ∂μ.prod μ := by
  let G (r : (X × X) × (Z × Z)) := K r.1 * (conj (f (r.1.1, r.2.1)) * g (r.1.2, r.2.2))
  have hG : Measurable G := (hK.comp measurable_fst).mul
    ((Complex.continuous_conj.measurable.comp (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst))).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  have hI : Integrable G ((μ.prod μ).prod (ν.prod ν)) := by
    apply (integrable_const (C * (R * S))).mono' hG.aestronglyMeasurable
    refine Eventually.of_forall (fun r ↦ ?_)
    change ‖K r.1 * (conj (f (r.1.1, r.2.1)) * g (r.1.2, r.2.2))‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hKB _) (mul_le_mul (hfB _) (hgB _) (norm_nonneg _) hR)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC
  rw [show (∫ r, G r ∂(μ.prod μ).prod (ν.prod ν)) = ∫ p, ∫ q, G (p, q) ∂ν.prod ν ∂μ.prod μ from
    integral_prod G hI]
  apply integral_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  change (∫ q : Z × Z, K p * (conj (f (p.1, q.1)) * g (p.2, q.2)) ∂ν.prod ν) = _
  rw [integral_const_mul, integral_prod_mul (fun z ↦ conj (f (p.1, z))) (fun z ↦ g (p.2, z)),
    integral_conj]

private theorem splitLoopEndpoints_joinConfiguration (b : Box) (m k : ℕ)
    (Y : LabelledEndpoints (b.withParticles m)) (z : LabelledEndpoints (b.withParticles k)) :
    splitLoopEndpoints (b.withParticles (m + k)) finSumFinEquiv
      (joinConfiguration m k b.side (Y.1, z.1), joinConfiguration m k b.side (Y.2, z.2)) = (Y, z) := by
  apply Prod.ext
  · rw [splitLoopEndpoints_fst]
    apply Prod.ext <;> funext i <;>
      simp only [restrictEndpoints, restrictConfiguration, Function.comp_apply, finSumFinEquiv_apply_left,
        joinConfiguration, Fin.addCases_left]
  · rw [splitLoopEndpoints_snd]
    apply Prod.ext <;> funext i <;>
      simp only [restrictEndpoints, restrictConfiguration, Function.comp_apply, finSumFinEquiv_apply_right,
        joinConfiguration, Fin.addCases_right]

private def markedHeatWaveIntegral (b : Box) (m k : ℕ) (h : ℝ)
    (x : Configuration (b.withParticles k)) (F : Configuration (b.withParticles (m + k)) → ℂ)
    (Y : Configuration (b.withParticles m)) : ℂ :=
  ∫ z, freeMarkedHeatWave (b.withParticles k) h x z * F (joinConfiguration m k b.side (Y, z))

set_option maxHeartbeats 1400000 in
private theorem integral_markedBufferTest_mul_waves (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (q : LabelledEndpoints (b.withParticles k))
    {F : Configuration (b.withParticles (m + k)) → ℂ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ Y, ‖F Y‖ ≤ M) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
    (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * markedBufferTest B e a h r q p ∂EndpointVolume B) =
      ∫ p : LabelledEndpoints A, (interactionKernel A (.hardSphere a) r p : ℂ) *
        (conj (markedHeatWaveIntegral b m k h q.1 F p.1) * markedHeatWaveIntegral b m k h q.2 F p.2)
          ∂EndpointVolume A := by
  intro A B e
  let C := b.withParticles k
  let X := Configuration A
  let Z := Configuration C
  let E := splitLoopEndpoints B e
  let μ := (volume : Measure X)
  let ν := (volume : Measure Z)
  let K (p : X × X) := (interactionKernel A (.hardSphere a) r p : ℂ)
  let f (x : Z) (p : X × Z) := freeMarkedHeatWave C h x p.2 * F (joinConfiguration m k b.side p)
  let G (p : LabelledEndpoints B) := conj (F p.1) * F p.2 * markedBufferTest B e a h r q p
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp
    (measurable_interactionKernel A (.hardSphere a) r)
  have hf (x : Z) : Measurable (f x) := by
    have hPair : Measurable (fun p : X × Z ↦ (x, p.2)) := measurable_const.prodMk measurable_snd
    exact ((measurable_freeMarkedHeatWave C h).comp hPair).mul
      (hF.comp (joinConfiguration_continuous m k b.side).measurable)
  have hJ (p : (X × X) × (Z × Z)) : E.symm p =
      (joinConfiguration m k b.side (p.1.1, p.2.1), joinConfiguration m k b.side (p.1.2, p.2.2)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (splitLoopEndpoints_joinConfiguration b m k p.1 p.2).symm
  obtain ⟨A₀, hA₀, hKa⟩ := interactionKernel_bounded A (.hardSphere a) hr
  obtain ⟨C₀, hC₀, hW⟩ := freeMarkedHeatWave_bounded C hh
  have hM₀ : 0 ≤ M := (norm_nonneg (F (fun _ ↦ 0))).trans (hM _)
  have hKB (p : X × X) : ‖K p‖ ≤ A₀ := by
    change ‖(interactionKernel A (.hardSphere a) r p : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg A (.hardSphere a) r p)]
    exact hKa p
  have hfB (x : Z) (p : X × Z) : ‖f x p‖ ≤ C₀ * M := by
    change ‖freeMarkedHeatWave C h x p.2 * F (joinConfiguration m k b.side p)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hW _ _) (hM _) (norm_nonneg _) hC₀
  have hE := measurePreserving_splitLoopEndpoints B e
  change (∫ p, G p ∂EndpointVolume B) = _
  calc
    _ = ∫ p : (X × X) × (Z × Z), G (E.symm p) ∂(μ.prod μ).prod (ν.prod ν) :=
      ((hE.symm E).integral_comp E.symm.measurableEmbedding G).symm
    _ = ∫ p : (X × X) × (Z × Z), K p.1 *
        (conj (f q.1 (p.1.1, p.2.1)) * f q.2 (p.1.2, p.2.2)) ∂(μ.prod μ).prod (ν.prod ν) := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun p ↦ ?_)
      have hEeq : splitLoopEndpoints B e (E.symm p) = p := E.apply_symm_apply p
      have h₁ : (E.symm p).1 = joinConfiguration m k b.side (p.1.1, p.2.1) := congrArg Prod.fst (hJ p)
      have h₂ : (E.symm p).2 = joinConfiguration m k b.side (p.1.2, p.2.2) := congrArg Prod.snd (hJ p)
      have hReal : conj (freeMarkedHeatWave C h q.1 p.2.1) = freeMarkedHeatWave C h q.1 p.2.1 := by
        rw [freeMarkedHeatWave_eq_endpointKernel, Complex.conj_ofReal]
      simp only [G, K, f, markedBufferTest, hEeq, h₁, h₂, map_mul, hReal]
      ac_rfl
    _ = _ := integral_bounded_split_waves μ ν (K := K) (f := f q.1) (g := f q.2)
      hK (hf _) (hf _) hA₀ (mul_nonneg hC₀ hM₀) hKB (hfB _) (hfB _)

private theorem hardSphereHeat_kernelPairing (b : Box) (a : {a : ℝ // 0 < a}) {r : ℝ}
    (hr : 0 < r) (x y : HardSphereL2 b a.val) :
    ⟪x, hardSphereHeat b a r hr.le y⟫_ℂ =
      ∫ p : LabelledEndpoints b, conj (x.val.val p.1) *
        (interactionKernel b (.hardSphere a) r p : ℂ) * y.val.val p.2 ∂EndpointVolume b := by
  have h := DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a hr) y
  change labelledHeat b (.hardSphere a) r hr (hardSphereZeroExtension b a y) =
    hardSphereZeroExtension b a (hardSphereHeat b a r hr.le y) at h
  change ⟪hardSphereZeroExtension b a x, hardSphereZeroExtension b a (hardSphereHeat b a r hr.le y)⟫_ℂ = _
  rw [← h]
  exact labelledHeat_kernelPairing b (.hardSphere a) hr _ _

set_option maxHeartbeats 1400000 in
/-- The falling factorial in the marked path law is precisely the product
of the two square-root factors in the packet annihilations. -/
theorem descFactorial_mul_integral_markedBufferTest_mul_eigenvector (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hL : 1 ≤ b.side.val)
    (q : LabelledEndpoints (b.withParticles k)) (i : HardSphereEigenIndex (b.withParticles (m + k)) a) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let e : Fin m ⊕ Fin k ≃ Fin B.particles := finSumFinEquiv
    let ψ := hardSphereEigenbasis B a i
    let Dx := hardSphereHeatAnnihilationProduct b a.val m hh hL k q.1 ψ
    let Dy := hardSphereHeatAnnihilationProduct b a.val m hh hL k q.2 ψ
    ((m + k).descFactorial k : ℂ) *
      (∫ p : LabelledEndpoints B, conj (ψ.val.val p.1) * ψ.val.val p.2 *
        markedBufferTest B e a h r q p ∂EndpointVolume B) =
          ⟪Dx, hardSphereHeat A a r hr.le Dy⟫_ℂ := by
  intro A B e ψ Dx Dy
  obtain ⟨M, F, hF, hM, hψ⟩ := exists_bounded_hardSphereEigenvector_representative B a i
  let n := (m + k).descFactorial k
  let d : ℂ := Real.sqrt (n : ℝ)
  let U := markedHeatWaveIntegral b m k h q.1 F
  let V := markedHeatWaveIntegral b m k h q.2 F
  let K (p : LabelledEndpoints A) := (interactionKernel A (.hardSphere a) r p : ℂ)
  have hψ' : ψ.val.val =ᵐ[volume] F := hψ
  have hX : Dx.val.val =ᵐ[volume] (fun Y ↦ d * U Y) :=
    hardSphereHeatAnnihilationProduct_ae_of_bounded b a.val m hh hL k q.1 ψ F M hF hM hψ'
  have hY : Dy.val.val =ᵐ[volume] (fun Y ↦ d * V Y) :=
    hardSphereHeatAnnihilationProduct_ae_of_bounded b a.val m hh hL k q.2 ψ F M hF hM hψ'
  have hU := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration A)))
    (ν := (volume : Measure (Configuration A)))).ae hX
  have hV := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration A)))
    (ν := (volume : Measure (Configuration A)))).ae hY
  let μ := (volume : Measure (Configuration B))
  have hP₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hψ'
  have hP₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hψ'
  have hd : conj d = d := Complex.conj_ofReal _
  have hd₂ : d * d = (n : ℂ) := by
    change ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    norm_cast
  calc
    _ = (n : ℂ) * ∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * markedBufferTest B e a h r q p
        ∂EndpointVolume B := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hP₁, hP₂] with p hp₁ hp₂
      change ψ.val.val p.1 = F p.1 at hp₁
      change ψ.val.val p.2 = F p.2 at hp₂
      rw [hp₁, hp₂]
    _ = (n : ℂ) * ∫ p : LabelledEndpoints A, K p * (conj (U p.1) * V p.2) ∂EndpointVolume A := by
      rw [integral_markedBufferTest_mul_waves b m k a hh hr q hF hM]
    _ = _ := by
      rw [← integral_const_mul, hardSphereHeat_kernelPairing A a hr]
      apply integral_congr_ae
      filter_upwards [hU, hV] with p hp₁ hp₂
      change Dx.val.val p.1 = d * U p.1 at hp₁
      change Dy.val.val p.2 = d * V p.2 at hp₂
      rw [hp₁, hp₂, map_mul, hd, ← hd₂]
      ac_rfl

end
end BoseEinstein

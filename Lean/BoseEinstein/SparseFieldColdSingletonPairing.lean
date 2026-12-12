import BoseEinstein.SparseFieldColdKernelTrace
import BoseEinstein.CanonicalMarkedColdSingletonSpectral

/-! Exact smeared singleton pairing with the original attractive bath bridge. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private integral_bounded_split_waves splitLoopEndpoints_joinConfiguration
  from BoseEinstein.MarkedBufferWavePairing
open private joinConfiguration_singleton_eq_merge from BoseEinstein.CanonicalMarkedColdSingletonSpectral
open private staticProbeKernel staticProbeKernel_measurable staticProbeKernel_norm_bound
  from BoseEinstein.StaticProbePathOperator

noncomputable section

theorem staticProbeAttractiveHeat_kernelPairing (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u v : HardSphereL2 b a.val) :
    ⟪u, staticProbeAttractiveHeat b a hf hfC ht v⟫_ℂ =
      ∫ p, conj (u.val.val p.1) * ((staticFieldEndpointKernel b (.hardSphere a) t f t p).toReal : ℂ) *
        v.val.val p.2 ∂EndpointVolume b := by
  let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  let hw₀ : ∀ x, 0 ≤ C - f x := fun x ↦ sub_nonneg.mpr (hfC x)
  let q := Real.exp (t * C * b.particles)
  change ⟪u.val.val, (q : ℂ) • staticProbePathOperator b (.hardSphere a) hw hw₀ ht v.val.val⟫_ℂ = _
  rw [inner_smul_right, staticProbePathOperator_kernelPairing b (.hardSphere a) hw hw₀ ht, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  change (q : ℂ) * (conj (u.val.val p.1) * staticProbeKernel b (.hardSphere a) t (fun x ↦ C - f x) p *
    v.val.val p.2) = conj (u.val.val p.1) * ((staticFieldEndpointKernel b (.hardSphere a) t f t p).toReal : ℂ) * v.val.val p.2
  rw [staticFieldEndpointKernel_toReal_attractive b (.hardSphere a) t hf hf₀ hfC, Complex.ofReal_mul]
  dsimp only [staticProbeKernel, q]
  ring

/-- The removed arc's exact bath bridge paired with the two copies of the same probe wave. -/
def coldAttractiveSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (s : ℝ)
    (f : Torus b.side → ℝ) (g : Torus b.side → ℂ) (p : LabelledEndpoints (b.withParticles (m + 1))) : ℂ :=
  let q := splitLoopEndpoints (b.withParticles (m + 1)) (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) p
  ((staticFieldEndpointKernel (b.withParticles m) (.hardSphere a) s f s q.1).toReal : ℂ) *
    (g (q.2.1 0) * conj (g (q.2.2 0)))

private theorem measurable_attractiveKernel (b : Box) (v : Interaction) (t : ℝ)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    Measurable (fun p : LabelledEndpoints b ↦ ((staticFieldEndpointKernel b v t f t p).toReal : ℂ)) := by
  simp_rw [staticFieldEndpointKernel_toReal_attractive b v t hf hf₀ hfC, Complex.ofReal_mul]
  have hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  exact (staticProbeKernel_measurable b v t hw).const_mul _

private theorem exists_bound_attractiveKernel (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : LabelledEndpoints b, ‖((staticFieldEndpointKernel b v t f t p).toReal : ℂ)‖ ≤ M := by
  have hw₀ : ∀ x, 0 ≤ C - f x := fun x ↦ sub_nonneg.mpr (hfC x)
  obtain ⟨M, hM, hB⟩ := staticProbeKernel_norm_bound b v hw₀ ht
  refine ⟨Real.exp (t * C * b.particles) * M, mul_nonneg (Real.exp_nonneg _) hM, fun p ↦ ?_⟩
  rw [staticFieldEndpointKernel_toReal_attractive b v t hf hf₀ hfC, Complex.ofReal_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hB p) (Real.exp_nonneg _)

theorem measurable_coldAttractiveSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    (s : ℝ) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {g : Torus b.side → ℂ} (hg : Measurable g) : Measurable (coldAttractiveSingletonSmearedTest b m a s f g) := by
  let E := splitLoopEndpoints (b.withParticles (m + 1)) (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1))
  exact ((measurable_attractiveKernel (b.withParticles m) (.hardSphere a) s hf hf₀ hfC).comp
    E.measurable.fst).mul ((hg.comp ((measurable_pi_apply 0).comp E.measurable.snd.fst)).mul
      (Complex.continuous_conj.measurable.comp (hg.comp ((measurable_pi_apply 0).comp E.measurable.snd.snd))))

theorem exists_bound_coldAttractiveSingletonSmearedTest (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s : ℝ} (hs : 0 < s) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {M : ℝ} (hM : 0 ≤ M) {g : Torus b.side → ℂ} (hg : ∀ x, ‖g x‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p, ‖coldAttractiveSingletonSmearedTest b m a s f g p‖ ≤ K := by
  obtain ⟨K, hK, hBound⟩ := exists_bound_attractiveKernel (b.withParticles m) (.hardSphere a) hs hf hf₀ hfC
  refine ⟨K * (M * M), by positivity, fun p ↦ ?_⟩
  unfold coldAttractiveSingletonSmearedTest
  rw [norm_mul, norm_mul, Complex.norm_conj]
  gcongr
  · exact hBound _
  · exact hg _
  · exact hg _

set_option maxHeartbeats 1600000 in
theorem exists_bounded_staticProbeAttractiveEigenvector_representative (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : HardSphereL2 b a.val) {E : ℝ}
    (hEigen : staticProbeAttractiveHeat b a hf hfC ht u = (Real.exp (-t * E) : ℂ) • u) :
    ∃ (M : ℝ) (F : Configuration b → ℂ), Measurable F ∧ (∀ X, ‖F X‖ ≤ M) ∧ u.val.val =ᵐ[volume] F := by
  let z : ℂ := Real.exp (-t * E)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let K (p : LabelledEndpoints b) : ℂ := (staticFieldEndpointKernel b (.hardSphere a) t f t p).toReal
  let G (X : Configuration b) := ∫ Y, K (X, Y) * u.val.val Y
  let F (X : Configuration b) := z⁻¹ * G X
  have hu : Measurable u.val.val := (Lp.stronglyMeasurable u.val.val).measurable
  have hK : Measurable K := measurable_attractiveKernel b (.hardSphere a) t hf hf₀ hfC
  have hG : Measurable G := (hK.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨M, hM, hB⟩ := exists_bound_attractiveKernel b (.hardSphere a) ht hf hf₀ hfC
  have huI : Integrable u.val.val (volume : Measure (Configuration b)) :=
    (Lp.memLp u.val.val).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨‖z⁻¹‖ * (M * ∫ Y, ‖u.val.val Y‖), F, hG.const_mul _, fun X ↦ ?_, ?_⟩
  · have hInt : Integrable (fun Y ↦ M * ‖u.val.val Y‖) (volume : Measure (Configuration b)) := huI.norm.const_mul _
    have hb : ‖G X‖ ≤ ∫ Y, M * ‖u.val.val Y‖ := by
      apply norm_integral_le_of_norm_le hInt
      refine Eventually.of_forall fun Y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    change ‖z⁻¹ * G X‖ ≤ ‖z⁻¹‖ * (M * ∫ Y, ‖u.val.val Y‖)
    rw [norm_mul, ← integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · have hRow := staticProbeAttractiveHeat_ae_row b a hf hf₀ hfC ht u
    rw [hEigen] at hRow
    filter_upwards [hRow, Lp.coeFn_smul z u.val.val] with X hX hZ
    have h : z * u.val.val X = G X := hZ.symm.trans hX
    change u.val.val X = z⁻¹ * G X
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

set_option maxHeartbeats 2500000 in
/-- A single tilted eigenvector pairing contracts the actual surviving bath bridge. -/
theorem integral_coldAttractiveSingletonSmearedTest_pairing (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a})
    {s : ℝ} (hs : 0 < s) {f : Torus b.side → ℝ} (hf : Measurable f) {K : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ K)
    (g : Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Torus b.side → ℂ)
    (hg : Measurable g₀) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, ‖g₀ x‖ ≤ M) (hgEq : g =ᵐ[volume] g₀)
    (ψ : HardSphereL2 (b.withParticles (m + 1)) a.val)
    {F : Configuration (b.withParticles (m + 1)) → ℂ} (hF : Measurable F)
    {N : ℝ} (hFB : ∀ X, ‖F X‖ ≤ N) (hψ : ψ.val.val =ᵐ[volume] F) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let D := hardSphereBathAnnihilation b m (Fin.last m) a.val g MeasurableSet.univ
    ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B, conj (ψ.val.val p.1) * ψ.val.val p.2 *
      coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B) =
      ⟪D ψ, staticProbeAttractiveHeat A a hf hfC hs (D ψ)⟫_ℂ := by
  intro A B D
  let C := b.withParticles 1
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration C))
  let X := Configuration A
  let Z := Configuration C
  let E := splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin B.particles)
  let K (p : X × X) : ℂ := (staticFieldEndpointKernel A (.hardSphere a) s f s p).toReal
  let u (p : X × Z) := conj (g₀ (p.2 0)) * F (joinConfiguration m 1 b.side p)
  let V (Y : X) := ∫ z, u (Y, z) ∂ν
  let d : ℂ := (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB _)
  have hK : Measurable K := measurable_attractiveKernel A (.hardSphere a) s hf hf₀ hfC
  have hu : Measurable u := (Complex.continuous_conj.measurable.comp
    (hg.comp ((measurable_pi_apply 0).comp measurable_snd))).mul (hF.comp (joinConfiguration_continuous m 1 b.side).measurable)
  have huB (p : X × Z) : ‖u p‖ ≤ M * N := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hgB _) (hFB _) (norm_nonneg _) hM
  obtain ⟨K₀, hK₀, hKBound⟩ := exists_bound_attractiveKernel A (.hardSphere a) hs hf hf₀ hfC
  have hV : D ψ |>.val.val =ᵐ[μ] fun Y ↦ d * V Y := by
    have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := (volume : Measure (Torus b.side)))).quasiMeasurePreserving
    have hFib := Measure.ae_ae_of_ae_prod
      (hSwap.ae ((measurePreserving_mergeSingletonBath b m (Fin.last m)).quasiMeasurePreserving.ae hψ))
    filter_upwards [hardSphereBathAnnihilation_ae b m (Fin.last m) g MeasurableSet.univ ψ, hFib] with Y hY hFY
    rw [hY, Measure.restrict_univ]
    congr 1
    calc
      _ = ∫ z : Torus b.side, conj (g₀ z) * F (mergeSingletonBath b m (Fin.last m) (z, Y)) := by
        apply integral_congr_ae
        filter_upwards [hgEq, hFY] with z hz hFz
        rw [hz]
        rw [show ψ.val.val (mergeSingletonBath b m (Fin.last m) (z, Y)) = _ from hFz]
        rfl
      _ = _ := by
        let G := fun z : Torus b.side ↦ conj (g₀ z) * F (mergeSingletonBath b m (Fin.last m) (z, Y))
        have hG : Measurable G := (Complex.continuous_conj.measurable.comp hg).mul
          (hF.comp ((measurePreserving_mergeSingletonBath b m (Fin.last m)).measurable.comp
            (measurable_id.prodMk measurable_const)))
        have hPres := measurePreserving_singletonConfiguration_apply C
        calc
          _ = ∫ z : Z, G (z 0) ∂ν := by
            rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable hG.aestronglyMeasurable]
          _ = _ := by
            apply integral_congr_ae
            refine Eventually.of_forall (fun z ↦ ?_)
            change G (z 0) = conj (g₀ (z 0)) * F (joinConfiguration m 1 b.side (Y, z))
            rw [joinConfiguration_singleton_eq_merge b m Y z]
  have hRepack (p : (X × X) × (Z × Z)) : E.symm p =
      (joinConfiguration m 1 b.side (p.1.1, p.2.1), joinConfiguration m 1 b.side (p.1.2, p.2.2)) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (splitLoopEndpoints_joinConfiguration b m 1 p.1 p.2).symm
  have hEndpoint :
      (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 * coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B) =
        ∫ q : LabelledEndpoints A, K q * (conj (V q.1) * V q.2) ∂EndpointVolume A := by
    let G := fun p : LabelledEndpoints B ↦ conj (F p.1) * F p.2 * coldAttractiveSingletonSmearedTest b m a s f g₀ p
    have hE := measurePreserving_splitLoopEndpoints B (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin B.particles)
    calc
      _ = ∫ p : (X × X) × (Z × Z), G (E.symm p) ∂(μ.prod μ).prod (ν.prod ν) :=
        ((hE.symm E).integral_comp E.symm.measurableEmbedding G).symm
      _ = ∫ p : (X × X) × (Z × Z), K p.1 * (conj (u (p.1.1, p.2.1)) * u (p.1.2, p.2.2))
          ∂(μ.prod μ).prod (ν.prod ν) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun p ↦ ?_)
        have hEval : coldAttractiveSingletonSmearedTest b m a s f g₀ (E.symm p) =
            K p.1 * (g₀ (p.2.1 0) * conj (g₀ (p.2.2 0))) := by
          change K (E (E.symm p)).1 * (g₀ ((E (E.symm p)).2.1 0) * conj (g₀ ((E (E.symm p)).2.2 0))) = _
          rw [E.apply_symm_apply]
        have h₀ := congrArg Prod.fst (hRepack p)
        have h₁ := congrArg Prod.snd (hRepack p)
        simp [G, hEval, h₀, h₁, u]
        ring
      _ = _ := integral_bounded_split_waves μ ν hK hu hu hK₀ (mul_nonneg hM hN) hKBound huB huB
  have hψ₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hψ₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration B)))
    (ν := (volume : Measure (Configuration B)))).ae hψ
  have hV₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hV
  have hV₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hV
  have hd : conj d = d := Complex.conj_ofReal _
  have hd₂ : d * d = ((m + 1 : ℕ) : ℂ) := by
    change ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = ((m + 1 : ℕ) : ℂ) * (∫ p : LabelledEndpoints B, conj (F p.1) * F p.2 *
        coldAttractiveSingletonSmearedTest b m a s f g₀ p ∂EndpointVolume B) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hψ₁, hψ₂] with p hp h'p
      change ψ.val.val p.1 = F p.1 at hp
      change ψ.val.val p.2 = F p.2 at h'p
      rw [hp, h'p]
    _ = _ := by
      rw [hEndpoint, staticProbeAttractiveHeat_kernelPairing A a hf hf₀ hfC hs, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hV₁, hV₂] with p hp h'p
      change (D ψ).val.val p.1 = d * V p.1 at hp
      change (D ψ).val.val p.2 = d * V p.2 at h'p
      rw [hp, h'p, map_mul, hd, ← hd₂]
      dsimp only [K]
      ring

end
end BoseEinstein

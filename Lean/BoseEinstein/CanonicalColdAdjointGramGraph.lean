import BoseEinstein.CanonicalColdAdjointEmbedding
import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.CanonicalMarkedColdHeatProduct
import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

/-! # Integrating the physical heat columns in the anti-normal embedding sum -/

namespace BoseEinstein

open MeasureTheory Filter OAI.HardSphere
open scoped ENNReal ComplexConjugate

open private measurable_coldHeatFeature from BoseEinstein.CanonicalMarkedColdHeatTraceClass
open private lintegral_configuration_prod from BoseEinstein.CanonicalMarkedColdHeatProduct
open private smearedArcWave from BoseEinstein.CanonicalMarkedColdSmearedTrace
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Integrated against the physical heat columns, the embedding sum
has one localized Gram edge from each added label to its image. The two
bath wave factors retain the exact complementary labels. -/
theorem lintegral_coldSmearedProductAdjointNorm_sq_le_GramEmbedding
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ))
    (v : HardSphereL2 (b.withParticles m) a.val)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) {N : ℝ}
    (hFB : ∀ X, ‖F X‖ ≤ N) (hFEq : v.val.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D (z : Configuration (b.withParticles k)) : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k (fun i ↦ g (z i))
    let split := splitConfiguration m k b.side
    (∫⁻ z, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
      (F := HardSphereL2 A a.val) (D z)) v‖ ^ 2)) ≤
      ∑ e : Fin k ↪ Fin B.particles, ∫⁻ X : Configuration B,
        (∏ i : Fin k, ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (X (Fin.natAdd m i)) (X (e i)))) *
          ENNReal.ofReal (‖F (split X).1‖ *
            ‖F (split (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).1‖) := by
  intro A B D split
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  let X := Configuration B
  let P := Configuration (b.withParticles k)
  let E := Fin k ↪ Fin B.particles
  let T := Torus b.side
  let μ := (volume : Measure X)
  let ν := (volume : Measure P)
  let G (x z : T) := coldLocalizedHeatFeature b.side h ψ x z
  let V (z : P) := coldUnprojectedCreationWave b m k (fun i x ↦ (G x (z i) : ℂ)) F
  let σ (e : E) := coldMarkedEmbeddingCompletion m k e
  let R (e : E) := relabelConfiguration B (σ e)
  let I (i : Fin k) := Fin.natAdd m i
  let w (e : E) (x : X) := ‖F (split x).1‖ * ‖F (split (R e x)).1‖
  let Q (e : E) (p : P × X) :=
    (∏ i, ENNReal.ofReal (G (p.2 (I i)) (p.1 i) * G (p.2 (e i)) (p.1 i))) * ENNReal.ofReal (w e p.2)
  have hG : Measurable (Function.uncurry G) := measurable_coldHeatFeature b.side h hψ
  have hGx (x : T) : Measurable (G x) := hG.comp (measurable_const.prodMk measurable_id)
  have hGz (z : T) : Measurable (fun x : T ↦ G x z) := hG.comp (measurable_id.prodMk measurable_const)
  have hG₀ (x z : T) : 0 ≤ G x z := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨C, hC, hHeat⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hh
  have hGB (x z : T) : ‖(G x z : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ x z)]
    have hθ : Real.sqrt (ψ x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hθ).trans (ENNReal.toReal_mono hC (hHeat x z))
  have hw (e : E) : Measurable (w e) := by
    have hSplit := (splitConfiguration_preserving m k b.side).measurable.fst
    exact ((hF.comp hSplit).norm).mul ((hF.comp (hSplit.comp (R e).measurable)).norm)
  have hQ (e : E) : Measurable (Q e) := by
    have hCoords (i : Fin k) (j : Fin B.particles) : Measurable (fun p : P × X ↦ (p.2 j, p.1 i)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
    have hP : Measurable (fun p : P × X ↦ ∏ i,
        ENNReal.ofReal (G (p.2 (I i)) (p.1 i) * G (p.2 (e i)) (p.1 i))) :=
      Finset.measurable_fun_prod _ fun i _ ↦ ((hG.comp (hCoords i (I i))).mul
        (hG.comp (hCoords i (e i)))).ennreal_ofReal
    exact hP.mul ((hw e).ennreal_ofReal.comp measurable_snd)
  have hMag (e : E) (z : P) (x : X) :
      ENNReal.ofReal (‖conj (V z x) * V z (R e x)‖) = Q e (z, x) := by
    have hVNorm (p : X) : ‖V z p‖ = ‖F (split p).1‖ * ∏ i, G (p (I i)) (z i) := by
      rw [show V z p = F (split p).1 * ∏ i, (G (p (I i)) (z i) : ℂ) from rfl, norm_mul, norm_prod]
      simp_rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ _ _)]
    have hR (i : Fin k) : R e x (I i) = x (e i) := by
      change relabelConfiguration B (σ e) x (Fin.natAdd m i) = _
      rw [relabelConfiguration_apply, coldMarkedEmbeddingCompletion_apply]
    rw [norm_mul, Complex.norm_conj, hVNorm, hVNorm]
    simp only [hR, Q, w]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (hG₀ _ _) (hG₀ _ _)), mul_comm]
  have hPt (z : P) : ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val)
      (F := HardSphereL2 A a.val) (D z)) v‖ ^ 2) ≤ ∑ e : E, ∫⁻ x : X, Q e (z, x) ∂μ := by
    let W (e : E) (x : X) := conj (V z x) * V z (R e x)
    have hUpper := hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_embedding_integral b m k a
      (fun i ↦ g (z i)) (fun i x ↦ (G x (z i) : ℂ)) ENNReal.toReal_nonneg
      (fun i ↦ Complex.continuous_ofReal.measurable.comp (hGz (z i))) (fun i x ↦ hGB x (z i))
      (fun i ↦ hg (z i)) v F hF hFB hFEq hSym
    refine (ENNReal.ofReal_le_ofReal hUpper).trans ?_
    change ENNReal.ofReal (∑ e : E, ∫ x : X, W e x ∂μ).re ≤ _
    refine (ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans (norm_sum_le _ _))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    apply Finset.sum_le_sum
    intro e _
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    exact lintegral_congr fun x ↦ (ofReal_norm _).symm.trans (hMag e z x)
  refine (lintegral_mono hPt).trans_eq ?_
  have hQrow (e : E) : Measurable (fun z : P ↦ ∫⁻ x : X, Q e (z, x) ∂μ) := (hQ e).lintegral_prod_right'
  rw [lintegral_finsetSum _ (fun e _ ↦ hQrow e)]
  apply Finset.sum_congr rfl
  intro e _
  rw [lintegral_lintegral_swap (hQ e).aemeasurable]
  apply lintegral_congr
  intro x
  let H (i : Fin k) (z : T) := ENNReal.ofReal (G (x (I i)) z * G (x (e i)) z)
  have hH (i : Fin k) : Measurable (H i) := ((hGx (x (I i))).mul (hGx (x (e i)))).ennreal_ofReal
  have hPi : Measurable (fun z : P ↦ ∏ i, H i (z i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hH i).comp (measurable_pi_apply i)
  change (∫⁻ z : P, (∏ i, H i (z i)) * ENNReal.ofReal (w e x) ∂ν) = _
  rw [lintegral_mul_const _ hPi, lintegral_configuration_prod b k H hH]
  apply congrArg (· * ENNReal.ofReal (w e x))
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ z, ENNReal.ofReal (G (x (I i)) z * G (x (e i)) z)) =
    ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ (x (I i)) (x (e i)))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coldLocalizedHeatFeature_mul b.side hh ψ _ _)
    (Eventually.of_forall fun z ↦ mul_nonneg (hG₀ _ z) (hG₀ _ z)),
    ← coldLocalizedHeatKernel_eq_integral_feature_mul b.side hh]

end
end BoseEinstein

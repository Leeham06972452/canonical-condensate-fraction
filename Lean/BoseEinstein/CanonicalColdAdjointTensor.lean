import BoseEinstein.CanonicalMarkedColdSmearedTrace
import BoseEinstein.BosonicProjection

/-! # The compressed creation product in physical coordinates -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace ENNReal

open private smearedArcWave measurable_smearedArcWave norm_smearedArcWave_le
  from BoseEinstein.CanonicalMarkedColdSmearedTrace

noncomputable section

private def coldJoinedConfiguration (b : Box) (m k : ℕ) :
    Configuration (b.withParticles m) × Configuration (b.withParticles k) ≃ᵐ
      Configuration (b.withParticles (m + k)) where
  toFun := joinConfiguration m k b.side
  invFun := splitConfiguration m k b.side
  left_inv := split_joinConfiguration m k b.side
  right_inv := join_splitConfiguration m k b.side
  measurable_toFun := (joinConfiguration_continuous m k b.side).measurable
  measurable_invFun := (splitConfiguration_continuous m k b.side).measurable

/-- Adjoining the marked one-particle waves to a bath wave before bosonic
symmetrization. Both blocks retain their original order. -/
def coldUnprojectedCreationWave (b : Box) (m k : ℕ)
    (g : Fin k → Torus b.side → ℂ) (F : Configuration (b.withParticles m) → ℂ)
    (X : Configuration (b.withParticles (m + k))) : ℂ :=
  let p := splitConfiguration m k b.side X
  F p.1 * smearedArcWave b k g p.2

theorem measurable_coldUnprojectedCreationWave (b : Box) (m k : ℕ)
    {g : Fin k → Torus b.side → ℂ} {F : Configuration (b.withParticles m) → ℂ}
    (hg : ∀ i, Measurable (g i)) (hF : Measurable F) :
    Measurable (coldUnprojectedCreationWave b m k g F) :=
  let hS := (splitConfiguration_preserving m k b.side).measurable
  (hF.comp hS.fst).mul ((measurable_smearedArcWave b k hg).comp hS.snd)

theorem memLp_coldUnprojectedCreationWave (b : Box) (m k : ℕ)
    {g : Fin k → Torus b.side → ℂ} {F : Configuration (b.withParticles m) → ℂ}
    (hg : ∀ i, Measurable (g i)) (hF : Measurable F) {M N : ℝ}
    (hgB : ∀ i x, ‖g i x‖ ≤ M) (hFB : ∀ X, ‖F X‖ ≤ N) :
    MemLp (coldUnprojectedCreationWave b m k g F) 2 volume := by
  refine MemLp.of_bound (measurable_coldUnprojectedCreationWave b m k hg hF).aestronglyMeasurable
    (N * M ^ k) (Eventually.of_forall fun X ↦ ?_)
  unfold coldUnprojectedCreationWave
  rw [norm_mul]
  exact mul_le_mul (hFB _) (norm_smearedArcWave_le b k hgB _) (norm_nonneg _) (by
    exact (norm_nonneg (F 0)).trans (hFB 0))

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The adjoint of the actual hard-sphere annihilation product is the
bosonic projection of the adjoining wave, followed by the hard-sphere
projection, with the physical falling-factorial normalization. -/
theorem hardSphereSmearedAnnihilationProduct_adjoint_eq_projectedTensor (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side)))
    (g₀ : Fin k → Torus b.side → ℂ)
    {M N : ℝ} (hM : 0 ≤ M) (hg : ∀ i, Measurable (g₀ i)) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M)
    (hgEq : ∀ i, g i =ᵐ[volume] g₀ i) (v : HardSphereL2 (b.withParticles m) a.val)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) (hFB : ∀ X, ‖F X‖ ≤ N)
    (hFEq : v.val.val =ᵐ[volume] F) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    letI := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k g
    let U := (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).toLp
      (coldUnprojectedCreationWave b m k g₀ F)
    ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D v =
      (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) •
        (hardSphereSubmodule B a.val).orthogonalProjectionOnto ((bosonicSubmodule B).orthogonalProjectionOnto U) := by
  intro A B D U
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let X := Configuration A
  let Z := Configuration (b.withParticles k)
  let μ : Measure X := volume
  let ν : Measure Z := volume
  let J := coldJoinedConfiguration b m k
  let c : ℂ := Real.sqrt ((m + k).descFactorial k : ℝ)
  let e := hardSphereEigenbasis B a
  have hJ : MeasurePreserving J (μ.prod ν) volume := joinConfiguration_preserving m k b.side
  have hU : U =ᵐ[volume] coldUnprojectedCreationWave b m k g₀ F :=
    (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).coeFn_toLp
  have hN : 0 ≤ N := (norm_nonneg (F 0)).trans (hFB 0)
  apply e.repr.injective
  ext j
  simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_smul_right (𝕜 := ℂ) (E := HardSphereL2 B a.val),
    (hardSphereSubmodule B a.val).inner_orthogonalProjectionOnto_eq_of_mem_left,
    (bosonicSubmodule B).inner_orthogonalProjectionOnto_eq_of_mem_left]
  obtain ⟨K, G, hG, hGB, hGEq⟩ := exists_bounded_hardSphereEigenvector_representative B a j
  have hK : 0 ≤ K := (norm_nonneg (G 0)).trans (hGB 0)
  let S := smearedArcWave b k g₀
  let V (p : X × Z) := conj (S p.2) * G (J p)
  have hV : Measurable V :=
    (Complex.continuous_conj.measurable.comp ((measurable_smearedArcWave b k hg).comp measurable_snd)).mul
      (hG.comp hJ.measurable)
  have hVB (p : X × Z) : ‖V p‖ ≤ M ^ k * K := by
    unfold V
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_smearedArcWave_le b k hgB _) (hGB _) (norm_nonneg _) (pow_nonneg hM _)
  have hDV : (D (e j)).val.val =ᵐ[μ] fun Y ↦ c * ∫ z, V (Y, z) ∂ν := by
    change (D (e j)).val.val =ᵐ[μ] fun Y ↦ c * ∫ z : Z, conj (S z) *
      G (joinConfiguration m k b.side (Y, z)) ∂ν
    simpa only [c, S, smearedArcWave, map_prod, D] using
      hardSphereSmearedAnnihilationProduct_ae_of_bounded b a.val m k g g₀ M hM hg hgB hgEq (e j)
        G K hK hG hGB hGEq
  let R (p : X × Z) := conj (V p) * F p.1
  have hR : Integrable R (μ.prod ν) := by
    refine (integrable_const ((M ^ k * K) * N)).mono'
      ((Complex.continuous_conj.measurable.comp hV).mul (hF.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    unfold R
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hVB p) (hFB p.1) (norm_nonneg _) (mul_nonneg (pow_nonneg hM _) hK)
  change ⟪(D (e j)).val.val, v.val.val⟫_ℂ = c * ⟪(e j).val.val, U⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ Y : X, c * (∫ z : Z, R (Y, z) ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hDV, hFEq] with Y hY hFY
      rw [hY, hFY, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      change F Y * (c * conj (∫ z : Z, V (Y, z) ∂ν)) = c * ∫ z : Z, R (Y, z) ∂ν
      have hConj : conj (∫ z : Z, V (Y, z) ∂ν) = ∫ z : Z, conj (V (Y, z)) ∂ν := by
        simpa only [Complex.conjCLE_apply] using
          (Complex.conjCLE.integral_comp_comm (fun z : Z ↦ V (Y, z)) (μ := ν)).symm
      rw [hConj]
      change _ = c * ∫ z : Z, conj (V (Y, z)) * F Y ∂ν
      rw [integral_mul_const]
      ring
    _ = c * ∫ p : X × Z, R p ∂μ.prod ν := by
      rw [integral_const_mul, integral_prod R hR]
    _ = _ := by
      rw [← hJ.integral_comp J.measurableEmbedding]
      apply congrArg (c * ·)
      apply integral_congr_ae
      filter_upwards [hJ.quasiMeasurePreserving.ae hU, hJ.quasiMeasurePreserving.ae hGEq] with p hpU hpG
      change U (J p) = coldUnprojectedCreationWave b m k g₀ F (J p) at hpU
      change (e j).val.val (J p) = G (J p) at hpG
      rw [RCLike.inner_apply, hpU, hpG, coldUnprojectedCreationWave,
        show splitConfiguration m k b.side (J p) = p from J.symm_apply_apply p]
      simp only [R, V, S, map_mul, starRingEnd_self_apply]
      ring

private theorem bosonicProjection_norm_sq_eq_inner (b : Box) (U : ConfigurationL2 b) :
    ‖(bosonicSubmodule b).orthogonalProjectionOnto U‖ ^ 2 =
      (⟪U, bosonicSymmetrization b U⟫_ℂ).re := by
  let u := (bosonicSubmodule b).orthogonalProjectionOnto U
  rw [bosonicSymmetrization_eq_starProjection]
  change ‖u‖ ^ 2 = (⟪U, u.val⟫_ℂ).re
  rw [← (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right u U]
  change ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm

set_option maxHeartbeats 1900000 in
/-- The bosonic part of the creation norm is the normalized sum of the
actual overlaps of the ordered wave with its physical relabellings. -/
theorem bosonicProjection_norm_sq_eq_permutation_integral (b : Box) (U : ConfigurationL2 b)
    (F : Configuration b → ℂ) (hU : U =ᵐ[volume] F) :
    ‖(bosonicSubmodule b).orthogonalProjectionOnto U‖ ^ 2 =
      ((b.particles.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
        ∫ X, conj (F X) * F (relabelConfiguration b σ X)).re := by
  rw [bosonicProjection_norm_sq_eq_inner, bosonicSymmetrization_apply, inner_smul_right, inner_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU, relabelL2_ae_eq b σ U,
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hU] with X hx hR hF
  rw [RCLike.inner_apply, hx, hR, mul_comm]
  exact congrArg (conj (F X) * ·) (show U (fun i ↦ X (σ i)) = _ from
    (congrArg U (funext (relabelConfiguration_apply b σ X)).symm).trans hF)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Dropping the final hard-core projection bounds every anti-normal
spectral summand by the permutation overlaps of the physical adjoining
wave with the exact falling-factorial factor. -/
theorem hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_permutation_integral
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side)))
    (g₀ : Fin k → Torus b.side → ℂ) {M N : ℝ} (hM : 0 ≤ M) (hg : ∀ i, Measurable (g₀ i))
    (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (v : HardSphereL2 (b.withParticles m) a.val)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) (hFB : ∀ X, ‖F X‖ ≤ N)
    (hFEq : v.val.val =ᵐ[volume] F) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k g
    let V := coldUnprojectedCreationWave b m k g₀ F
    ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D) v‖ ^ 2 ≤
      ((m + k).descFactorial k : ℝ) * (((B.particles.factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin B.particles),
          ∫ X, conj (V X) * V (relabelConfiguration B σ X)).re) := by
  intro A B D V
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let U := (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).toLp V
  have hU : U =ᵐ[volume] V := (memLp_coldUnprojectedCreationWave b m k hg hF hgB hFB).coeFn_toLp
  let u := (bosonicSubmodule B).orthogonalProjectionOnto U
  have hEq := hardSphereSmearedAnnihilationProduct_adjoint_eq_projectedTensor b m k a g g₀
    hM hg hgB hgEq v F hF hFB hFEq
  dsimp only at hEq
  change (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D) v =
    (Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) • (hardSphereSubmodule B a.val).orthogonalProjectionOnto u at hEq
  have hP : ‖(hardSphereSubmodule B a.val).orthogonalProjectionOnto u‖ ≤ ‖u‖ :=
    (hardSphereSubmodule B a.val).norm_orthogonalProjectionOnto_apply_le u
  rw [hEq]
  change ‖(Real.sqrt ((m + k).descFactorial k : ℝ) : ℂ) •
    ((hardSphereSubmodule B a.val).orthogonalProjectionOnto u).val.val‖ ^ 2 ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← bosonicProjection_norm_sq_eq_permutation_integral B U V hU]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2) (Nat.cast_nonneg _)

end
end BoseEinstein

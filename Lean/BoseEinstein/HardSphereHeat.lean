import BoseEinstein.HardSphereUpstreamForm
import OAI.Analysis.HardSphere.Operators.KilledTransitionFormHeat

/-!
# The hard-sphere heat semigroup and killed paths

The checked killed-path representation is applied to the common
Dirichlet resolvent eigenfunctions. This transfers the full labelled
path pairing to the physical bosonic heat semigroup.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

set_option maxHeartbeats 650000

variable (b : Box) (a : {a : ℝ // 0 < a})

/-- Zero extension from the Dirichlet sector to the full labelled space. -/
def hardSphereZeroExtension : HardSphereL2 b a.val →L[ℂ] ConfigurationL2 b :=
  (bosonicSubmodule b).subtypeL.comp (hardSphereSubmodule b a.val).subtypeL

private def hardSphereHeatWeight (t : ℝ) (i : HardSphereEigenIndex b a) : ℂ :=
  (Real.exp (-t * hardSphereEigenenergy b a i) : ℝ)

private theorem norm_hardSphereHeatWeight_le_one {t : ℝ} (ht : 0 ≤ t) (i : HardSphereEigenIndex b a) :
    ‖hardSphereHeatWeight b a t i‖ ≤ 1 := by
  rw [hardSphereHeatWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (hardSphereEigenenergy_nonneg b a i))

private def heatDiagonalInBasis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (weight : ι → ℂ) (hweight : ∀ i, ‖weight i‖ ≤ 1) : H →L[ℂ] H :=
  let F := B.repr.toContinuousLinearEquiv
  F.symm.toContinuousLinearMap.comp ((diagonalLp weight zero_le_one hweight).comp F.toContinuousLinearMap)

private theorem heatDiagonalInBasis_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (weight : ι → ℂ) (hweight : ∀ i, ‖weight i‖ ≤ 1) (i : ι) :
    heatDiagonalInBasis B weight hweight (B i) = weight i • B i := by
  classical
  apply B.repr.injective
  apply lp.ext
  funext j
  change B.repr (B.repr.symm (diagonalLp weight zero_le_one hweight (B.repr (B i)))) j =
    B.repr (weight i • B i) j
  rw [B.repr.apply_symm_apply, diagonalLp_apply_apply, map_smul, B.repr_self, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Ne.symm hij]

/-- Exponentiating the Dirichlet Hamiltonian in its orthonormal eigenbasis. -/
def hardSphereHeat (t : ℝ) (ht : 0 ≤ t) : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  heatDiagonalInBasis (hardSphereEigenbasis b a) (hardSphereHeatWeight b a t)
    (norm_hardSphereHeatWeight_le_one b a ht)

theorem hardSphereHeat_eigenbasis (t : ℝ) (ht : 0 ≤ t) (i : HardSphereEigenIndex b a) :
    hardSphereHeat b a t ht (hardSphereEigenbasis b a i) =
      (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • hardSphereEigenbasis b a i :=
  heatDiagonalInBasis_apply _ _ _ _

open OAI.HardSphere in
theorem killedTransition_hardSphereEigenvector {t : ℝ} (ht : 0 < t) (i : HardSphereEigenIndex b a) :
    killedTransition b.particles b.side a.val t (hardSphereEigenvector b a i).val =
      (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • (hardSphereEigenvector b a i).val := by
  let ψ := (hardSphereEigenvector b a i).val
  let R := formResolvent b.particles b.side a.val
  let _ : Algebra ℝ (ConfigurationL2 b →L[ℂ] ConfigurationL2 b) := Algebra.restrictScalars ℝ ℂ _
  have hR : R ψ = i.1.re • ψ :=
    HardSphereCompatibility.formResolvent_hardSphereEigenvector b a i
  have hs : IsSelfAdjoint R := (formResolvent_isPositive b.particles b.side a.val).isSelfAdjoint
  have h := cfc_eigen_apply R hs (heatScalar t) (heatScalar_smooth t).continuous
    i.1.re ((heatScalar_smooth t).differentiable (by norm_num)).differentiableAt ψ hR
  rw [killedTransition_eq_formHeat b.particles b.side a.val ht]
  change cfc (p := IsSelfAdjoint) (heatScalar t) R ψ = _
  rw [h, heatScalar_of_pos ht (hardSphereEigenvalue_pos b a i)]
  have he : t - t / i.1.re = -t * hardSphereEigenenergy b a i := by
    rw [hardSphereEigenenergy, div_eq_mul_inv]
    ring
  rw [he]
  rfl

open OAI.HardSphere in
theorem killedTransition_comp_hardSphereZeroExtension {t : ℝ} (ht : 0 < t) :
    (killedTransition b.particles b.side a.val t).comp (hardSphereZeroExtension b a) =
      (hardSphereZeroExtension b a).comp (hardSphereHeat b a t ht.le) := by
  have hd : Dense (Submodule.span ℂ (Set.range (hardSphereEigenbasis b a)) : Set (HardSphereL2 b a.val)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (hardSphereEigenbasis b a).dense_span]
    rfl
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨i, rfl⟩
  change killedTransition b.particles b.side a.val t (hardSphereEigenvector b a i).val =
    hardSphereZeroExtension b a (hardSphereHeat b a t ht.le (hardSphereEigenbasis b a i))
  rw [hardSphereHeat_eigenbasis b a, map_smul]
  exact killedTransition_hardSphereEigenvector b a ht i

open OAI.HardSphere in
theorem hardSphereHeat_pathPairing {t : ℝ} (ht : 0 < t) (x y : HardSphereL2 b a.val) :
    ⟪x, hardSphereHeat b a t ht.le y⟫_ℂ =
      ∫ ω, conj (x.val.val (ω 0)) * y.val.val (ω 1) ∂killedPathLaw b.particles b.side a.val t := by
  have h := DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a ht) y
  change killedTransition b.particles b.side a.val t (hardSphereZeroExtension b a y) =
    hardSphereZeroExtension b a (hardSphereHeat b a t ht.le y) at h
  change ⟪hardSphereZeroExtension b a x, hardSphereZeroExtension b a (hardSphereHeat b a t ht.le y)⟫_ℂ = _
  rw [← h]
  exact killedTransition_pairing b.particles b.side a.val t _ _

open OAI.HardSphere in
theorem hardSpherePartitionFunction_pathPairings (T : Temperature) :
    partitionFunction (hardSphereEigenenergy b a) T =
      ∑' i : HardSphereEigenIndex b a,
        (∫ ω, conj ((hardSphereEigenbasis b a i).val.val (ω 0)) *
          (hardSphereEigenbasis b a i).val.val (ω 1) ∂killedPathLaw b.particles b.side a.val T.val⁻¹).re := by
  let t := T.val⁻¹
  have ht : 0 < t := inv_pos.2 T.property
  apply tsum_congr
  intro i
  let ψ := hardSphereEigenbasis b a i
  have hψ : ‖ψ‖ = 1 := (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
  have hPair := hardSphereHeat_pathPairing b a ht ψ ψ
  have hEq : ⟪ψ, hardSphereHeat b a t ht.le ψ⟫_ℂ =
      (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) := by
    rw [show hardSphereHeat b a t ht.le ψ = (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) • ψ
      from hardSphereHeat_eigenbasis b a t ht.le i, inner_smul_right ψ ψ,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, hψ]
    norm_num
  have hboltzmann : boltzmannWeight (hardSphereEigenenergy b a) T i = Real.exp (-t * hardSphereEigenenergy b a i) := by
    unfold boltzmannWeight
    congr 1
    simp only [t, div_eq_mul_inv]
    ring
  have hRe := congrArg Complex.re (hEq.symm.trans hPair)
  exact hboltzmann.trans (by simpa only [Complex.ofReal_re, t, ψ] using hRe)

end
end BoseEinstein

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenbasis of an injective compact self-adjoint operator

Finite-dimensional orthonormal bases of the eigenspaces combine to form a
Hilbert basis. The spectral index records eigenvalues and their multiplicities.
-/

namespace BoseEinstein

open Module.End
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One index for each element of an orthonormal basis of each eigenspace. -/
abbrev CompactEigenIndex (A : H →L[ℂ] H) := Σ μ : ℂ, Fin (Module.finrank ℂ (eigenspace A.toLinearMap μ))

private theorem compactEigenspace_finiteDimensional (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hi : Function.Injective A) (μ : ℂ) :
    FiniteDimensional ℂ (eigenspace A.toLinearMap μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [eigenspace_zero, LinearMap.ker_eq_bot.2 hi]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ hμ

private def compactEigenspaceBasis (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hi : Function.Injective A) (μ : ℂ) :
    OrthonormalBasis (Fin (Module.finrank ℂ (eigenspace A.toLinearMap μ))) ℂ
      (eigenspace A.toLinearMap μ) := by
  letI := compactEigenspace_finiteDimensional A hc hi μ
  exact stdOrthonormalBasis ℂ _

private def compactEigenvector (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hi : Function.Injective A)
    (i : CompactEigenIndex A) : H :=
  (compactEigenspaceBasis A hc hi i.1 i.2).val

private theorem orthonormal_compactEigenvector (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) : Orthonormal ℂ (compactEigenvector A hc hi) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs).orthogonalFamily_eigenspaces
    |>.orthonormal_sigma_orthonormal (fun μ ↦ (compactEigenspaceBasis A hc hi μ).orthonormal)

private theorem orthogonalComplement_span_compactEigenvector (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) :
    (Submodule.span ℂ (Set.range (compactEigenvector A hc hi)))ᗮ = ⊥ := by
  have hspan (μ : ℂ) : eigenspace A.toLinearMap μ ≤
      Submodule.span ℂ (Set.range (compactEigenvector A hc hi)) := by
    let E := eigenspace A.toLinearMap μ
    let basis := (compactEigenspaceBasis A hc hi μ).toBasis
    have hE : E = Submodule.span ℂ (E.subtype '' Set.range basis) := by
      rw [← Submodule.map_span, basis.span_eq, Submodule.map_subtype_top]
    change E ≤ _
    rw [hE]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨μ, j⟩, rfl⟩
  apply bot_unique
  rw [← A.orthogonalComplement_iSup_eigenspaces_eq_bot hc
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs)]
  exact Submodule.orthogonal_le (iSup_le hspan)

/-- A complete orthonormal family of eigenvectors of the compact operator. -/
def compactEigenbasis (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hi : Function.Injective A)
    (hs : IsSelfAdjoint A) : HilbertBasis (CompactEigenIndex A) ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_compactEigenvector A hc hi hs)
    (orthogonalComplement_span_compactEigenvector A hc hi hs)

theorem compactEigenbasis_mem_eigenspace (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) (i : CompactEigenIndex A) :
    compactEigenbasis A hc hi hs i ∈ eigenspace A.toLinearMap i.1 := by
  rw [compactEigenbasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (compactEigenspaceBasis A hc hi i.1 i.2).property

theorem compactEigenvalue_ofReal_re (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) (i : CompactEigenIndex A) :
    (i.1.re : ℂ) = i.1 := by
  have hv : HasEigenvector A.toLinearMap i.1 (compactEigenbasis A hc hi hs i) :=
    ⟨compactEigenbasis_mem_eigenspace A hc hi hs i, (compactEigenbasis A hc hi hs).orthonormal.ne_zero i⟩
  exact RCLike.conj_eq_iff_re.1 ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs)
    |>.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector hv))

theorem compactEigenbasis_apply (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) (i : CompactEigenIndex A) :
    A (compactEigenbasis A hc hi hs i) = (i.1.re : ℂ) • compactEigenbasis A hc hi hs i := by
  rw [compactEigenvalue_ofReal_re A hc hi hs i]
  exact mem_eigenspace_iff.1 (compactEigenbasis_mem_eigenspace A hc hi hs i)

theorem compactEigenvalue_re_ne_zero (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hs : IsSelfAdjoint A) (i : CompactEigenIndex A) : i.1.re ≠ 0 := by
  intro h
  have hz := compactEigenbasis_apply A hc hi hs i
  rw [h, Complex.ofReal_zero, zero_smul, ← map_zero A] at hz
  exact (compactEigenbasis A hc hi hs).orthonormal.ne_zero i (hi hz)

end
end BoseEinstein

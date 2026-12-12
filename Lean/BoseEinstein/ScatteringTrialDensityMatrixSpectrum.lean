import BoseEinstein.ScatteringTrialDensityMatrix

/-!
# Spectral resolution of the filtered waves

The compact Gram operator is diagonalized on the closure of the range
of the adjoint. Dividing its images by the square roots of the positive
eigenvalues gives normalized eigenvectors of the density operator.
-/

namespace BoseEinstein

open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {C U H : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Gram operator restricted to its closed support. -/
def scatteringTrialSupportedGram (A : C →L[ℂ] H) :
    formWaveSpace A.adjoint →L[ℂ] formWaveSpace A.adjoint :=
  (formWaveEmbedding A.adjoint).comp (A.comp (formWaveSpace A.adjoint).subtypeL)

private theorem scatteringTrialSupportedGram_compact (A : C →L[ℂ] H)
    (hA : IsCompactOperator A) : IsCompactOperator (scatteringTrialSupportedGram A) :=
  ((hA.comp_clm (formWaveSpace A.adjoint).subtypeL).clm_comp (formWaveEmbedding A.adjoint))

private theorem scatteringTrialSupportedGram_selfAdjoint (A : C →L[ℂ] H) :
    IsSelfAdjoint (scatteringTrialSupportedGram A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪A.adjoint (A (x : C)), (y : C)⟫_ℂ = ⟪(x : C), A.adjoint (A (y : C))⟫_ℂ
  rw [A.adjoint_inner_left, A.adjoint_inner_right]

private theorem scatteringTrialSupportedGram_injective (A : C →L[ℂ] H) :
    Function.Injective (scatteringTrialSupportedGram A) := by
  apply (LinearMap.ker_eq_bot.1 _ : Function.Injective (scatteringTrialSupportedGram A).toLinearMap)
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  have hxA : A (x : C) = 0 := by
    have h := congrArg Subtype.val hx
    change A.adjoint (A (x : C)) = 0 at h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← A.adjoint_inner_right, h, inner_zero_right]
  have h := x.property
  change (x : C) ∈ A.adjoint.toLinearMap.range.topologicalClosure at h
  rw [← A.orthogonal_ker] at h
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).1 h _ hxA)

/-- Each index records a nonzero eigenvalue with its multiplicity. -/
abbrev ScatteringTrialEigenIndex (A : C →L[ℂ] H) :=
  CompactEigenIndex (scatteringTrialSupportedGram A)

/-- An orthonormal basis of the closed Gram support. -/
def scatteringTrialGramBasis (A : C →L[ℂ] H) (hA : IsCompactOperator A) :
    HilbertBasis (ScatteringTrialEigenIndex A) ℂ (formWaveSpace A.adjoint) :=
  compactEigenbasis _ (scatteringTrialSupportedGram_compact A hA)
    (scatteringTrialSupportedGram_injective A) (scatteringTrialSupportedGram_selfAdjoint A)

/-- The positive density eigenvalue attached to a Gram basis vector. -/
def scatteringTrialEigenvalue {A : C →L[ℂ] H} (i : ScatteringTrialEigenIndex A) : ℝ := i.1.re

theorem scatteringTrialGram_eigen (A : C →L[ℂ] H) (hA : IsCompactOperator A)
    (i : ScatteringTrialEigenIndex A) :
    scatteringTrialGram A (scatteringTrialGramBasis A hA i : C) =
      (scatteringTrialEigenvalue i : ℂ) • (scatteringTrialGramBasis A hA i : C) :=
  congrArg Subtype.val (compactEigenbasis_apply _ _ _ _ i)

theorem scatteringTrialEigenvalue_pos (A : C →L[ℂ] H) (hA : IsCompactOperator A)
    (i : ScatteringTrialEigenIndex A) : 0 < scatteringTrialEigenvalue i := by
  have h := scatteringTrialGram_eigen A hA i
  let x := scatteringTrialGramBasis A hA i
  have hx : ‖(x : C)‖ = 1 := (scatteringTrialGramBasis A hA).orthonormal.norm_eq_one i
  change A.adjoint (A (x : C)) = (i.1.re : ℂ) • (x : C) at h
  have heq : ⟪A (x : C), A (x : C)⟫_ℂ = (i.1.re : ℂ) := by
    rw [← A.adjoint_inner_right, h, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one]
  have hu : ‖A (x : C)‖ ^ 2 = i.1.re := by
    rw [inner_self_eq_norm_sq_to_K] at heq
    have hre := congrArg Complex.re heq
    change ((‖A (x : C)‖ : ℂ) ^ 2).re = (i.1.re : ℂ).re at hre
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  change 0 < i.1.re
  exact lt_of_le_of_ne (hu ▸ sq_nonneg _) (Ne.symm (compactEigenvalue_re_ne_zero _
    (scatteringTrialSupportedGram_compact A hA) (scatteringTrialSupportedGram_injective A)
    (scatteringTrialSupportedGram_selfAdjoint A) i))

/-- The normalized density eigenvector is lifted by the form synthesis. -/
def scatteringTrialEigenform (A : C →L[ℂ] H) (hA : IsCompactOperator A) (S : C →L[ℂ] U)
    (i : ScatteringTrialEigenIndex A) : U :=
  ((Real.sqrt (scatteringTrialEigenvalue i) : ℂ)⁻¹) • S (scatteringTrialGramBasis A hA i : C)

omit [CompleteSpace U] in
theorem scatteringTrialEigenform_orthonormal (J : U →L[ℂ] H) (S : C →L[ℂ] U)
    (hA : IsCompactOperator (J.comp S)) :
    Orthonormal ℂ (J ∘ scatteringTrialEigenform (J.comp S) hA S) := by
  classical
  let A := J.comp S
  let B := scatteringTrialGramBasis A hA
  have hGram (j : ScatteringTrialEigenIndex A) :
      A.adjoint (A (B j : C)) = (scatteringTrialEigenvalue j : ℂ) • (B j : C) :=
    scatteringTrialGram_eigen A hA j
  refine orthonormal_iff_ite.2 (fun i j ↦ ?_)
  simp only [Function.comp_apply, scatteringTrialEigenform, map_smul]
  change ⟪((Real.sqrt (scatteringTrialEigenvalue i) : ℂ)⁻¹) • A (B i : C),
    ((Real.sqrt (scatteringTrialEigenvalue j) : ℂ)⁻¹) • A (B j : C)⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, ← A.adjoint_inner_right, hGram, inner_smul_right]
  simp only [map_inv₀, Complex.conj_ofReal]
  change _ * (_ * (_ * ⟪B i, B j⟫_ℂ)) = _
  rw [(orthonormal_iff_ite.mp B.orthonormal) i j]
  by_cases h : i = j
  · subst j
    simp only [ite_true, mul_one]
    have hEigen := scatteringTrialEigenvalue_pos A hA i
    have hroot := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEigen).ne'
    field_simp [hroot]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hEigen.le]
  · simp [h]

omit [CompleteSpace U] in
theorem scatteringTrialDensity_eigen (J : U →L[ℂ] H) (S : C →L[ℂ] U)
    (hA : IsCompactOperator (J.comp S)) (i : ScatteringTrialEigenIndex (J.comp S)) :
    scatteringTrialDensity (J.comp S) (J (scatteringTrialEigenform (J.comp S) hA S i)) =
      (scatteringTrialEigenvalue i : ℂ) • J (scatteringTrialEigenform (J.comp S) hA S i) := by
  let A := J.comp S
  let B := scatteringTrialGramBasis A hA
  let c := ((Real.sqrt (scatteringTrialEigenvalue i) : ℂ)⁻¹)
  have hGram : A.adjoint (A (B i : C)) = (scatteringTrialEigenvalue i : ℂ) • (B i : C) :=
    scatteringTrialGram_eigen A hA i
  have h : J (scatteringTrialEigenform A hA S i) = c • A (B i : C) := map_smul J _ _
  rw [h, map_smul]
  change c • A (A.adjoint (A (B i : C))) = (scatteringTrialEigenvalue i : ℂ) • (c • A (B i : C))
  rw [hGram, map_smul, smul_comm c]

omit [CompleteSpace U] in
/-- The density is the spectral sum of the transferred Gram vectors.
This identity includes its action on the orthogonal complement of the
wave support. -/
theorem scatteringTrialDensity_hasSum_eigenform (J : U →L[ℂ] H) (S : C →L[ℂ] U)
    (hA : IsCompactOperator (J.comp S)) (x : H) :
    HasSum (fun i ↦ (scatteringTrialEigenvalue i : ℂ) •
      (⟪J (scatteringTrialEigenform (J.comp S) hA S i), x⟫_ℂ •
        J (scatteringTrialEigenform (J.comp S) hA S i))) (scatteringTrialDensity (J.comp S) x) := by
  let A := J.comp S
  let Q := formWaveSpace A.adjoint
  let B := scatteringTrialGramBasis A hA
  let z := formWaveEmbedding A.adjoint x
  have h := (A.comp Q.subtypeL).hasSum (B.hasSum_repr z)
  refine h.congr_fun (fun i ↦ ?_)
  rw [map_smul, B.repr_apply_apply]
  change _ = ⟪(B i : C), A.adjoint x⟫_ℂ • A (B i : C)
  rw [A.adjoint_inner_right]
  have hx : J (scatteringTrialEigenform A hA S i) =
      ((Real.sqrt (scatteringTrialEigenvalue i) : ℂ)⁻¹) • A (B i : C) := map_smul J _ _
  rw [hx, inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul, smul_smul]
  congr 1
  have hEigen := scatteringTrialEigenvalue_pos A hA i
  have hroot := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEigen).ne'
  field_simp [hroot]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hEigen.le]

end
end BoseEinstein

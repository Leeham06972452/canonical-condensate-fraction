import BoseEinstein.HilbertDiagonal
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Weighted covariance of a spectral resolution under a unitary -/

namespace BoseEinstein

open Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable {I E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] in
private theorem diagonalInBasis_comm_of_offDiagonal (A : HilbertBasis I ℂ E) (U : E →L[ℂ] E)
    (a : I → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (hOff : ∀ i j, a i ≠ a j → ⟪A i, U (A j)⟫_ℂ = 0) :
    (diagonalInBasis A a hC ha).comp U = U.comp (diagonalInBasis A a hC ha) := by
  apply ContinuousLinearMap.ext_on (s := range A)
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, A.dense_span]
    rfl
  · rintro _ ⟨j, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, diagonalInBasis_apply_basis, map_smul]
    apply A.repr.injective
    ext i
    rw [repr_diagonalInBasis_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      HilbertBasis.repr_apply_apply]
    by_cases h : a i = a j
    · rw [h]
    · rw [hOff i j h, mul_zero, mul_zero]

/-- A unitary which mixes only equal-weight eigenvectors preserves the weighted
rank-one covariance of the basis in any Hilbert space into which it is embedded. -/
theorem weightedSpectralCovariance_eq_of_unitary (A : HilbertBasis I ℂ E) (U : E ≃ₗᵢ[ℂ] E)
    (ι : E →L[ℂ] H) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hOff : ∀ i j, p i ≠ p j → ⟪A i, U (A j)⟫_ℂ = 0) (x : H) :
    (∑' i, p i * ‖⟪x, ι (U (A i))⟫_ℂ‖ ^ 2) = ∑' i, p i * ‖⟪x, ι (A i)⟫_ℂ‖ ^ 2 := by
  let a (i : I) : ℂ := Real.sqrt (p i)
  have ha (i : I) : ‖a i‖ ≤ 1 := by
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hp₁ i)).trans_eq Real.sqrt_one
  let D := diagonalInBasis A a zero_le_one ha
  have hDU : D.comp U.toLinearIsometry.toContinuousLinearMap = U.toLinearIsometry.toContinuousLinearMap.comp D :=
    diagonalInBasis_comm_of_offDiagonal A _ a zero_le_one ha
      (fun i j h ↦ hOff i j (fun he ↦ h (congrArg (fun y : ℝ ↦ (Real.sqrt y : ℂ)) he)))
  have hComm (y : E) : D (U y) = U (D y) :=
    congrArg (fun L : E →L[ℂ] E ↦ L y) hDU
  have hSquare (y : E) : (∑' i, p i * ‖⟪y, A i⟫_ℂ‖ ^ 2) = ‖D y‖ ^ 2 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (A.repr (D y))
    rw [A.repr.norm_map] at h
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    refine (h.congr_fun fun i ↦ ?_).tsum_eq
    symm
    change ‖A.repr (diagonalInBasis A a zero_le_one ha y) i‖ ^ 2 = _
    rw [repr_diagonalInBasis_apply, HilbertBasis.repr_apply_apply, norm_mul, mul_pow,
      norm_inner_symm (𝕜 := ℂ) (A i) y]
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i)]
  let y := ι.adjoint x
  have h₁ (i : I) : ⟪x, ι (U (A i))⟫_ℂ = ⟪U.symm y, A i⟫_ℂ := by
    rw [← ι.adjoint_inner_left]
    change ⟪y, U (A i)⟫_ℂ = _
    have h := U.inner_map_map (U.symm y) (A i)
    rwa [U.apply_symm_apply] at h
  have h₂ (i : I) : ⟪x, ι (A i)⟫_ℂ = ⟪y, A i⟫_ℂ := (ι.adjoint_inner_left _ _).symm
  simp_rw [h₁, h₂, hSquare]
  rw [← U.norm_map (D (U.symm y)), ← hComm, U.apply_symm_apply]

end
end BoseEinstein

import BoseEinstein.ScatteringTrialPhysicalFredholmSpectrum

/-!
# Geometric series of the finite source resolvent
-/

namespace BoseEinstein

open WithLp Matrix
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open private scatteringMatrixLin_mul inner_scatteringMatrixLin_conjTranspose_left
  from BoseEinstein.ScatteringTrialFiniteGaussianLaplace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scatteringMatrixQuadratic_diagonal (v : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    scatteringMatrixQuadratic (diagonal (fun i ↦ (v i : ℂ))) x =
      ∑ i, v i * ‖ofLp x i‖ ^ 2 := by
  unfold scatteringMatrixQuadratic
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ofLp ((diagonal (fun j ↦ (v j : ℂ))).toEuclideanLin x) i = (v i : ℂ) * ofLp x i
    from Matrix.mulVec_diagonal _ _ _]
  rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem scatteringMatrixQuadratic_unitary (U : unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    scatteringMatrixQuadratic (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U A) x =
      scatteringMatrixQuadratic A ((U : Matrix ι ι ℂ)ᴴ.toEuclideanLin x) := by
  unfold scatteringMatrixQuadratic
  rw [Unitary.conjStarAlgAut_apply]
  let V := (U : Matrix ι ι ℂ)
  change (⟪x, (V * A * Vᴴ).toEuclideanLin x⟫_ℂ).re = _
  rw [scatteringMatrixLin_mul, scatteringMatrixLin_mul]
  have h := inner_scatteringMatrixLin_conjTranspose_left Vᴴ x (A.toEuclideanLin (Vᴴ.toEuclideanLin x))
  rw [conjTranspose_conjTranspose] at h
  exact congrArg Complex.re h.symm

private theorem scatteringHermitian_inverse_one_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian)
    (h₁ : ∀ i, |hS.eigenvalues i| < 1) :
    (1 - S)⁻¹ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hS.eigenvectorUnitary
      (diagonal (fun i ↦ Complex.ofReal (1 - hS.eigenvalues i)⁻¹)) := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hS.eigenvectorUnitary
  let e := hS.eigenvalues
  have hsub : 1 - S = C (diagonal (fun i ↦ ((1 - e i : ℝ) : ℂ))) := by
    rw [hS.spectral_theorem, ← map_one C, ← map_sub]
    congr 1
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    rfl
  apply Matrix.inv_eq_right_inv
  rw [hsub, ← map_mul, ← map_one C]
  congr 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Complex.ofReal_inv, mul_inv_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr ((le_abs_self _).trans_lt (h₁ i))).ne'

/-- The noncentral quadratic resolvent has its exact open-chain power
series for a finite Hermitian strict contraction. -/
theorem hasSum_scatteringHermitian_sourceResolvent {S : Matrix ι ι ℂ} (hS : S.IsHermitian)
    (h₁ : ∀ i, |hS.eigenvalues i| < 1) (x : EuclideanSpace ℂ ι) :
    HasSum (fun n : ℕ ↦ scatteringMatrixQuadratic (S ^ n) x)
      (scatteringMatrixQuadratic ((1 - S)⁻¹) x) := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hS.eigenvectorUnitary
  let e := hS.eigenvalues
  let y := (hS.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.toEuclideanLin x
  have hPow (n : ℕ) : S ^ n = C (diagonal (fun i ↦ Complex.ofReal (e i ^ n))) := by
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ M ^ n) hS.spectral_theorem
    have hd : (diagonal (fun i ↦ (e i : ℂ))) ^ n = diagonal (fun i ↦ Complex.ofReal (e i ^ n)) := by
      rw [diagonal_pow]
      apply congrArg diagonal
      funext i
      change ((e i : ℂ) ^ n) = (e i ^ n : ℝ)
      exact (Complex.ofReal_pow _ _).symm
    exact h.trans ((map_pow C _ _).symm.trans (congrArg C hd))
  rw [scatteringHermitian_inverse_one_sub hS h₁, scatteringMatrixQuadratic_unitary,
    scatteringMatrixQuadratic_diagonal]
  have hs (i : ι) := (hasSum_geometric_of_abs_lt_one (h₁ i)).mul_right (‖ofLp y i‖ ^ 2)
  apply (hasSum_sum (s := Finset.univ) (fun i _ ↦ hs i)).congr_fun
  intro n
  rw [hPow, scatteringMatrixQuadratic_unitary, scatteringMatrixQuadratic_diagonal]

end
end BoseEinstein


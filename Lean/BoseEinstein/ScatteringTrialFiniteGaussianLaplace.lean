import BoseEinstein.ScatteringTrialFiniteGaussianRadial

/-!
# Completing the finite thermal Gaussian square
-/

namespace BoseEinstein

open MeasureTheory Set WithLp
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scatteringMatrixLin_mul (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  apply ofLp_injective 2
  exact (Matrix.mulVec_mulVec (ofLp x) M N).symm

private theorem scatteringMatrixLin_add (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x := by
  rw [map_add, LinearMap.add_apply]

private theorem scatteringMatrixLin_one (x : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  apply ofLp_injective 2
  exact Matrix.one_mulVec _

private theorem inner_scatteringMatrixLin_conjTranspose_left (M : Matrix ι ι ℂ)
    (x y : EuclideanSpace ℂ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, M.conjTranspose.toEuclideanLin y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (ofLp y) ⬝ᵥ star (M *ᵥ ofLp x) = (M.conjTranspose *ᵥ ofLp y) ⬝ᵥ star (ofLp x)
  rw [Matrix.star_mulVec, dotProduct_comm (ofLp y), ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- The finite Gaussian precision after adding a nonnegative quadratic
weight to a circular Gaussian with linear noise map `T`. -/
def scatteringGaussianPrecision (K T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + T.conjTranspose * K * T

theorem scatteringGaussianPrecision_posDef {K T : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    (scatteringGaussianPrecision K T).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hK.conjTranspose_mul_mul_same T)

/-- The shift of the centered integration coordinate in the weighted
finite Gaussian integral. -/
def scatteringGaussianSquareShift (K T : Matrix ι ι ℂ) (d : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  (scatteringGaussianPrecision K T)⁻¹.toEuclideanLin
    (T.conjTranspose.toEuclideanLin (K.toEuclideanLin d))

private theorem scatteringGaussianPrecision_squareShift {K T : Matrix ι ι ℂ} (hK : K.PosSemidef)
    (d : EuclideanSpace ℂ ι) :
    (scatteringGaussianPrecision K T).toEuclideanLin (scatteringGaussianSquareShift K T d) =
      T.conjTranspose.toEuclideanLin (K.toEuclideanLin d) := by
  let M := scatteringGaussianPrecision K T
  unfold scatteringGaussianSquareShift
  change M.toEuclideanLin (M⁻¹.toEuclideanLin _) = _
  rw [← scatteringMatrixLin_mul, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (scatteringGaussianPrecision_posDef hK).isUnit),
    scatteringMatrixLin_one]

/-- The residual source exponent after completing the square. -/
def scatteringGaussianSource (K T : Matrix ι ι ℂ) (d : EuclideanSpace ℂ ι) : ℝ :=
  scatteringMatrixQuadratic K d - scatteringMatrixQuadratic (scatteringGaussianPrecision K T)
    (scatteringGaussianSquareShift K T d)

private theorem scatteringGaussian_completeSquare {K T : Matrix ι ι ℂ} (hK : K.PosSemidef)
    (d x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 + scatteringMatrixQuadratic K (d + T.toEuclideanLin x) =
      scatteringGaussianSource K T d + scatteringMatrixQuadratic
        (scatteringGaussianPrecision K T) (x + scatteringGaussianSquareShift K T d) := by
  let M := scatteringGaussianPrecision K T
  let w := scatteringGaussianSquareShift K T d
  let f := T.toEuclideanLin
  let p := K.toEuclideanLin
  let H := M.toEuclideanLin
  have hKsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hK.isHermitian
  have hMsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (scatteringGaussianPrecision_posDef (T := T) hK).isHermitian
  have hw : H w = T.conjTranspose.toEuclideanLin (p d) :=
    scatteringGaussianPrecision_squareShift hK d
  have hM (x : EuclideanSpace ℂ ι) : H x = x + T.conjTranspose.toEuclideanLin (p (f x)) := by
    unfold H M scatteringGaussianPrecision
    rw [scatteringMatrixLin_add, scatteringMatrixLin_one, scatteringMatrixLin_mul, scatteringMatrixLin_mul]
  have hCross (v : EuclideanSpace ℂ ι) : ⟪f x, v⟫_ℂ = ⟪x, T.conjTranspose.toEuclideanLin v⟫_ℂ :=
    inner_scatteringMatrixLin_conjTranspose_left T x v
  have hNorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hReInner (u v : EuclideanSpace ℂ ι) : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
    rw [← inner_conj_symm u v, Complex.conj_re]
  have hk : (⟪d, p (f x)⟫_ℂ).re = (⟪f x, p d⟫_ℂ).re :=
    (congrArg Complex.re (hKsym d (f x)).symm).trans (hReInner _ _)
  have hh : (⟪w, H x⟫_ℂ).re = (⟪x, H w⟫_ℂ).re :=
    (congrArg Complex.re (hMsym w x).symm).trans (hReInner _ _)
  unfold scatteringGaussianSource scatteringMatrixQuadratic
  change ‖x‖ ^ 2 + (⟪d + f x, p (d + f x)⟫_ℂ).re =
    (⟪d, p d⟫_ℂ).re - (⟪w, H w⟫_ℂ).re + (⟪x + w, H (x + w)⟫_ℂ).re
  simp only [map_add, inner_add_left, inner_add_right, Complex.add_re]
  rw [hk, hh, hCross (p d), hw, hM, inner_add_right, Complex.add_re, hNorm, hCross]
  ring

/-- The exact determinant and noncentral source factor of a finite
complex Gaussian with a nonnegative matrix quadratic weight. -/
theorem lintegral_scatteringStandardGaussian_quadratic
    {K T : Matrix ι ι ℂ} (hK : K.PosSemidef) (d : EuclideanSpace ℂ ι) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-scatteringMatrixQuadratic K
      (d + T.toEuclideanLin (toLp 2 z)))) ∂scatteringStandardGaussian ι) =
      ENNReal.ofReal (((scatteringGaussianPrecision K T).det.re)⁻¹ *
        Real.exp (-scatteringGaussianSource K T d)) := by
  rw [← lintegral_scatteringStandardGaussian_completedSquare (scatteringGaussianPrecision_posDef hK)
    (scatteringGaussianSquareShift K T d) (scatteringGaussianSource K T d)]
  apply lintegral_congr
  intro z
  congr 2
  linarith only [scatteringGaussian_completeSquare (T := T) hK d (toLp 2 z)]

end
end BoseEinstein


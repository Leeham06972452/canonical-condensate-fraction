import BoseEinstein.ScatteringTrialFiniteFredholmNormalization

/-!
# The noncentral source in the weighted fugacity resolvent
-/

namespace BoseEinstein

open Matrix WithLp
open scoped ComplexOrder Matrix BigOperators InnerProductSpace ComplexConjugate

open private scatteringVacuumRoot realDiagonal_conjTranspose scatteringVacuumRoot_mul_noise
  scatteringNoise_mul_vacuumRoot scatteringGaussianPrecision_congruence
  from BoseEinstein.ScatteringTrialFiniteFredholmNormalization
open private scatteringMatrixLin_mul inner_scatteringMatrixLin_conjTranspose_left
  scatteringGaussianPrecision_squareShift from BoseEinstein.ScatteringTrialFiniteGaussianLaplace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scatteringVacuumRoot_isUnit {q : ι → ℝ} (hq : ∀ i, q i < 1) :
    IsUnit (scatteringVacuumRoot q) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [scatteringVacuumRoot, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hq i))).ne')

private theorem scatteringGaussianPrecision_inverse_congruence {q : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q i)
    (hq₁ : ∀ i, q i < 1) {K : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    (scatteringGaussianPrecision K (scatteringThermalNoiseMatrix q))⁻¹ =
      scatteringVacuumRoot q * (1 - scatteringWeightedFugacity q K)⁻¹ * scatteringVacuumRoot q := by
  let T := scatteringThermalNoiseMatrix q
  let M := scatteringGaussianPrecision K T
  let V := scatteringVacuumRoot q
  let F := 1 - scatteringWeightedFugacity q K
  have hV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp (scatteringVacuumRoot_isUnit hq₁)
  have hM : IsUnit M := (scatteringGaussianPrecision_posDef hK).isUnit
  have he : V * M * V = F := scatteringGaussianPrecision_congruence hq₀ hq₁ K
  have hv : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr hV
  have hProd : IsUnit (V * M * V) := (hv.mul hM).mul hv
  have hF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp (he ▸ hProd)
  have hW : F * V⁻¹ = V * M := by
    rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ hV]
  change M⁻¹ = V * F⁻¹ * V
  apply Matrix.inv_eq_left_inv
  calc
    _ = V * F⁻¹ * (F * V⁻¹) := by rw [hW]; noncomm_ring
    _ = _ := by
      rw [← mul_assoc (V * F⁻¹) F V⁻¹, mul_assoc V F⁻¹ F, Matrix.nonsing_inv_mul _ hF,
        mul_one, Matrix.mul_nonsing_inv _ hV]

/-- The noncentral source factor uses the same physical dilute thermal
fugacity resolvent as the loop determinant. -/
theorem scatteringGaussianSource_eq_fugacityResolvent {q : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q i)
    (hq₁ : ∀ i, q i < 1) {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (d : EuclideanSpace ℂ ι) :
    let b := (scatteringFugacityRoot q).toEuclideanLin (K.toEuclideanLin d)
    scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d =
      scatteringMatrixQuadratic K d -
        (⟪b, ((1 - scatteringWeightedFugacity q K)⁻¹).toEuclideanLin b⟫_ℂ).re := by
  intro b
  let T := scatteringThermalNoiseMatrix q
  let V := scatteringVacuumRoot q
  let R := scatteringFugacityRoot q
  let M := scatteringGaussianPrecision K T
  let F := 1 - scatteringWeightedFugacity q K
  let w := scatteringGaussianSquareShift K T d
  let p := K.toEuclideanLin d
  have hT : Tᴴ = T := realDiagonal_conjTranspose _
  have hR : Rᴴ = R := realDiagonal_conjTranspose _
  have hw : M.toEuclideanLin w = T.toEuclideanLin p := by
    rw [← hT]
    exact scatteringGaussianPrecision_squareShift hK d
  have hw' : T.toEuclideanLin w = R.toEuclideanLin (F⁻¹.toEuclideanLin b) := by
    change T.toEuclideanLin (M⁻¹.toEuclideanLin (Tᴴ.toEuclideanLin p)) = _
    rw [hT, show M⁻¹ = V * F⁻¹ * V from scatteringGaussianPrecision_inverse_congruence hq₀ hq₁ hK,
      scatteringMatrixLin_mul, scatteringMatrixLin_mul, ← scatteringMatrixLin_mul T V,
      ← scatteringMatrixLin_mul V T, scatteringNoise_mul_vacuumRoot hq₁, scatteringVacuumRoot_mul_noise hq₁]
  unfold scatteringGaussianSource
  congr 1
  change (⟪w, M.toEuclideanLin w⟫_ℂ).re = (⟪b, F⁻¹.toEuclideanLin b⟫_ℂ).re
  rw [hw, ← hT, ← inner_scatteringMatrixLin_conjTranspose_left, show T.toEuclideanLin w = _ from hw',
    inner_scatteringMatrixLin_conjTranspose_left, hR]
  change (⟪F⁻¹.toEuclideanLin b, b⟫_ℂ).re = (⟪b, F⁻¹.toEuclideanLin b⟫_ℂ).re
  rw [← inner_conj_symm (F⁻¹.toEuclideanLin b) b, Complex.conj_re]

end
end BoseEinstein


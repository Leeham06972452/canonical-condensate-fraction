import BoseEinstein.ScatteringTrialFiniteFredholmResolventSeries

/-!
# The constant-mode source as powers of the weighted fugacity
-/

namespace BoseEinstein

open WithLp Matrix
open scoped ComplexOrder Matrix BigOperators InnerProductSpace ComplexConjugate
open private scatteringMatrixLin_mul scatteringMatrixLin_one inner_scatteringMatrixLin_conjTranspose_left
  from BoseEinstein.ScatteringTrialFiniteGaussianLaplace
open private scatteringVacuumRoot scatteringGaussianPrecision_congruence realDiagonal_conjTranspose
  from BoseEinstein.ScatteringTrialFiniteFredholmNormalization
open private scatteringVacuumRoot_isUnit from BoseEinstein.ScatteringTrialFiniteFredholmSource

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
/-- When the physical displacement is in a single fugacity eigenspace,
the noncentral exponent is the diagonal resolvent of the same weighted
fugacity matrix as the loop determinant. -/
theorem scatteringGaussianSource_eq_constantModeResolvent {q : ι → ℝ}
    (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i, q i < 1)
    {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (hH : (1 - K).PosSemidef)
    {z : ℝ} (hz : 0 < z) (d : EuclideanSpace ℂ ι)
    (hd : (scatteringFugacityRoot q).toEuclideanLin d = (Real.sqrt z : ℂ) • d) :
    let S := scatteringWeightedFugacity q K;
    -scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d =
      ((1 - z) ^ 2 * scatteringMatrixQuadratic ((1 - S)⁻¹) d - (1 - z) * ‖d‖ ^ 2) / z := by
  intro S
  let R := scatteringFugacityRoot q
  let F := 1 - S
  let M := scatteringGaussianPrecision K (scatteringThermalNoiseMatrix q)
  let a := Real.sqrt z
  let δ := 1 - z
  let P := F.toEuclideanLin
  let U := F⁻¹.toEuclideanLin
  let b := R.toEuclideanLin (K.toEuclideanLin d)
  have hD : a ^ 2 = z := Real.sq_sqrt hz.le
  have hR : Rᴴ = R := realDiagonal_conjTranspose _
  have hS : S.IsHermitian := (scatteringWeightedFugacity_posSemidef q hH).isHermitian
  have hF : F.IsHermitian := Matrix.isHermitian_one.sub hS
  have hP := Matrix.isSymmetric_toEuclideanLin_iff.mpr hF
  have hV := scatteringVacuumRoot_isUnit hq₁
  have hMu : IsUnit M := (scatteringGaussianPrecision_posDef hK).isUnit
  have hCong : scatteringVacuumRoot q * M * scatteringVacuumRoot q = F :=
    scatteringGaussianPrecision_congruence hq₀ hq₁ K
  have hFu : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (hCong ▸ ((hV.mul hMu).mul hV))
  have hU (x : EuclideanSpace ℂ ι) : U (P x) = x := by
    change F⁻¹.toEuclideanLin (F.toEuclideanLin x) = _
    rw [← scatteringMatrixLin_mul, Matrix.nonsing_inv_mul _ hFu, scatteringMatrixLin_one]
  have hPU (x : EuclideanSpace ℂ ι) : P (U x) = x := by
    change F.toEuclideanLin (F⁻¹.toEuclideanLin x) = _
    rw [← scatteringMatrixLin_mul, Matrix.mul_nonsing_inv _ hFu, scatteringMatrixLin_one]
  have hSd : S.toEuclideanLin d = (a : ℂ) • ((a : ℂ) • d - b) := by
    change (R * (1 - K) * R).toEuclideanLin d = _
    rw [scatteringMatrixLin_mul, hd, map_smul, scatteringMatrixLin_mul,
      map_sub, LinearMap.sub_apply, scatteringMatrixLin_one, map_sub, hd]
  have hPd : P d = d - S.toEuclideanLin d := by
    change (1 - S).toEuclideanLin d = _
    rw [map_sub, LinearMap.sub_apply, scatteringMatrixLin_one]
  have hb : (a : ℂ) • b = P d - (δ : ℂ) • d := by
    rw [hPd, hSd, smul_sub, smul_smul, ← sq, ← Complex.ofReal_pow, hD]
    unfold δ
    push_cast
    module
  have hdRe : (⟪d, d⟫_ℂ).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
  have hsRe : (⟪d, S.toEuclideanLin d⟫_ℂ).re =
      z * (‖d‖ ^ 2 - scatteringMatrixQuadratic K d) := by
    change (⟪d, (R * (1 - K) * R).toEuclideanLin d⟫_ℂ).re = _
    rw [scatteringMatrixLin_mul, scatteringMatrixLin_mul,
      ← hR, ← inner_scatteringMatrixLin_conjTranspose_left, hR,
      show R.toEuclideanLin d = (a : ℂ) • d from hd,
      map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_left_comm,
      ← mul_assoc, ← sq, ← Complex.ofReal_pow, hD,
      map_sub, LinearMap.sub_apply, scatteringMatrixLin_one, inner_sub_right, Complex.re_ofReal_mul,
      Complex.sub_re, hdRe, scatteringMatrixQuadratic]
  have hPcross : ⟪P d, U d⟫_ℂ = ⟪d, d⟫_ℂ := by
    change ⟪F.toEuclideanLin d, U d⟫_ℂ = _
    rw [hP d (U d), show F.toEuclideanLin (U d) = d from hPU d]
  have hPSelf : (⟪P d, d⟫_ℂ).re = (⟪d, P d⟫_ℂ).re := by
    rw [← inner_conj_symm (P d) d, Complex.conj_re]
  have hB : z * (⟪b, U b⟫_ℂ).re =
      (⟪d, P d⟫_ℂ).re - 2 * δ * ‖d‖ ^ 2 + δ ^ 2 * (⟪d, U d⟫_ℂ).re := by
    have he : (⟪(a : ℂ) • b, U ((a : ℂ) • b)⟫_ℂ).re = z * (⟪b, U b⟫_ℂ).re := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_left_comm,
        ← mul_assoc, ← sq, ← Complex.ofReal_pow, hD, Complex.re_ofReal_mul]
    rw [← he, hb, map_sub, map_smul, hU]
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      Complex.sub_re, hPcross, hPSelf, Complex.re_ofReal_mul, hdRe]
    ring
  unfold scatteringMatrixQuadratic at hsRe ⊢
  rw [scatteringGaussianSource_eq_fugacityResolvent hq₀ hq₁ hK d]
  change -(scatteringMatrixQuadratic K d - (⟪b, U b⟫_ℂ).re) =
    (δ ^ 2 * (⟪d, U d⟫_ℂ).re - δ * ‖d‖ ^ 2) / z
  have hPRe : (⟪d, P d⟫_ℂ).re = ‖d‖ ^ 2 - (⟪d, S.toEuclideanLin d⟫_ℂ).re := by
    rw [hPd, inner_sub_right, Complex.sub_re, hdRe]
  rw [eq_div_iff hz.ne']
  rw [hPRe, show (⟪d, S.toEuclideanLin d⟫_ℂ).re =
    z * (‖d‖ ^ 2 - scatteringMatrixQuadratic K d) from hsRe] at hB
  dsimp only [δ] at hB ⊢
  linarith only [hB, show z * (scatteringMatrixQuadratic K d) =
    scatteringMatrixQuadratic K d * z from mul_comm _ _]

end
end BoseEinstein


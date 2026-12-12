import BoseEinstein.ScatteringTrialFiniteFredholmOpenChain

/-!
# Open-chain coefficients for the actual finite Weyl displacement
-/

namespace BoseEinstein

open MeasureTheory WithLp Matrix
open scoped ENNReal ComplexOrder Matrix BigOperators InnerProductSpace ComplexConjugate
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

private theorem scatteringFugacityRoot_displacement (L : SideLength) (A : Finset Mode)
    (β m D : ℝ) :
    (scatteringFugacityRoot (fun k : A ↦ massiveIdealModeWeight L β m k.val)).toEuclideanLin
      (toLp 2 (scatteringFiniteThermalDisplacement L A D)) =
      (Real.sqrt (Real.exp (-(β * m))) : ℂ) • toLp 2 (scatteringFiniteThermalDisplacement L A D) := by
  apply ofLp_injective 2
  funext k
  change (diagonal (fun j : A ↦ (Real.sqrt (massiveIdealModeWeight L β m j.val) : ℂ)) *ᵥ
      scatteringFiniteThermalDisplacement L A D) k =
    (Real.sqrt (Real.exp (-(β * m))) : ℂ) * scatteringFiniteThermalDisplacement L A D k
  rw [Matrix.mulVec_diagonal]
  by_cases hk : k.val = 0
  · have hQ : massiveIdealModeWeight L β m k.val = Real.exp (-(β * m)) := by
      rw [hk, massiveIdealModeWeight, idealModeGap, momentumNorm_sq_eq_sum]
      simp
    rw [hQ]
  · simp only [scatteringFiniteThermalDisplacement, ite_eq_right hk, mul_zero]

private theorem norm_sq_scatteringFiniteThermalDisplacement (L : SideLength) (A : Finset Mode)
    (hA : (0 : Mode) ∈ A) {D : ℝ} (hD : 0 ≤ D) :
    ‖(toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)‖ ^ 2 =
      D * L.val ^ 3 := by
  classical
  let k₀ : A := ⟨0, hA⟩
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_single k₀]
  · change ‖scatteringFiniteThermalDisplacement L A D k₀‖ ^ 2 = _
    rw [scatteringFiniteThermalDisplacement, ite_eq_left rfl, constantOrbitalDisplacement,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg hD (pow_nonneg L.property.le _))]
  · intro k hk
    have hk₀ : k.val ≠ 0 := fun he ↦ hk (Subtype.ext he)
    change ‖scatteringFiniteThermalDisplacement L A D k‖ ^ 2 = _
    simp [scatteringFiniteThermalDisplacement, hk₀]

/-- For the actual finite thermal torus compression the diagonal
resolvent terms have precisely the displaced zero-mode prefactors
that produce the open-chain contribution. -/
theorem hasSum_scatteringFiniteThermal_openSource (L : SideLength) (A : Finset Mode)
    (hA : (0 : Mode) ∈ A) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    let z := Real.exp (-(β * m))
    let K := scatteringFourierWeight L A (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg)
      (fun _ ↦ tsub_le_self)
    let d := (toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)
    let S := scatteringWeightedFugacity q K
    HasSum (fun n : ℕ ↦ ((1 - z) ^ 2 / z) * scatteringMatrixQuadratic (S ^ n) d)
      ((1 - z) / z * (D * L.val ^ 3) -
        scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d) := by
  intro q z K d S
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hq (k : A) := scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val
  have hqz (k : A) : q k ≤ z := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le)
  have hK : K.PosSemidef :=
    scatteringFourierWeight_posSemidef L A (measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  have hH : (1 - K).PosSemidef := by
    have h := scatteringFourierWeight_complement L A hg hg₁
    change K + scatteringFourierWeight L A hg hg₁ = 1 at h
    rw [← h, add_sub_cancel_left]
    exact scatteringFourierWeight_posSemidef L A hg hg₁
  have hS : S.PosSemidef := scatteringWeightedFugacity_posSemidef q hH
  have hEigen (i : A) : |hS.isHermitian.eigenvalues i| < 1 := by
    rw [abs_of_nonneg (hS.eigenvalues_nonneg i)]
    exact (scatteringWeightedFugacity_eigenvalues_le (fun k ↦ (hq k).1.le) hK hH hqz i).trans_lt hz₁
  have hSum := (hasSum_scatteringHermitian_sourceResolvent hS.isHermitian hEigen d).mul_left ((1 - z) ^ 2 / z)
  have he := scatteringGaussianSource_eq_constantModeResolvent
    (fun k ↦ (hq k).1.le) (fun k ↦ (hq k).2) hK hH hz d (scatteringFugacityRoot_displacement L A β m D)
  have hNorm : ‖d‖ ^ 2 = D * L.val ^ 3 := norm_sq_scatteringFiniteThermalDisplacement L A hA hD
  have hr : ((1 - z) ^ 2 / z) * scatteringMatrixQuadratic ((1 - S)⁻¹) d =
      (1 - z) / z * (D * L.val ^ 3) -
        scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d := by
    rw [← hNorm]
    change -scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d =
      ((1 - z) ^ 2 * scatteringMatrixQuadratic ((1 - S)⁻¹) d - (1 - z) * ‖d‖ ^ 2) / z at he
    rw [← neg_neg (scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d), he]
    ring
  exact hr ▸ hSum

end
end BoseEinstein


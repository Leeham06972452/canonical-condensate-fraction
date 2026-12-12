import BoseEinstein.ScatteringTrialFiniteSpatialGenerating

/-!
# Uniform majorant over the finite cutoffs and all list lengths
-/

namespace BoseEinstein

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix BigOperators ComplexOrder InnerProductSpace
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition
open private norm_sq_scatteringFiniteThermalDisplacement from BoseEinstein.ScatteringTrialPhysicalFredholmSourceSeries

noncomputable section

/-- A geometric summable majorant for the normalized loop and chain
series, uniform over finite collections of physical Fourier modes. -/
def scatteringSpatialLogMajorant (L : SideLength) (β m D : ℝ) (n : ℕ) : ℝ :=
  let z := Real.exp (-(β * m))
  (2 * (∑' k, massiveIdealModeWeight L β m k) + 2 * ((1 - z) ^ 2 / z) * (D * L.val ^ 3)) * z ^ n

theorem summable_scatteringSpatialLogMajorant (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (D : ℝ) : Summable (scatteringSpatialLogMajorant L β m D) := by
  have h₁ : Real.exp (-(β * m)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) h₁).mul_left _

/-- Every finite normalized coefficient is bounded by the same
summable length-indexed majorant. -/
theorem norm_scatteringFiniteSpatialLogTerm_le (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) (n : ℕ) :
    ‖scatteringFiniteSpatialLogTerm L A β m D hg n‖ ≤ scatteringSpatialLogMajorant L β m D n := by
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let z := Real.exp (-(β * m))
  let C := (1 - z) ^ 2 / z
  let U := ∑' k, massiveIdealModeWeight L β m k
  let K := scatteringFourierWeight L A
    (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  let S := scatteringWeightedFugacity q K
  let d := (toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) hz.le
  have hq (k : A) := scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val
  have hqz (k : A) : q k ≤ z := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le)
  have hQ : ∑ k : A, q k ≤ U := (Finset.sum_attach A (massiveIdealModeWeight L β m)).trans_le
    ((summable_massiveIdealModeWeight L hβ m).sum_le_tsum A (fun _ _ ↦ Real.exp_nonneg _))
  have hK : K.PosSemidef :=
    scatteringFourierWeight_posSemidef L A (measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  have hH : (1 - K).PosSemidef := by
    have h := scatteringFourierWeight_complement L A hg hg₁
    change K + scatteringFourierWeight L A hg hg₁ = 1 at h
    rw [← h, add_sub_cancel_left]
    exact scatteringFourierWeight_posSemidef L A hg hg₁
  have hS : S.PosSemidef := scatteringWeightedFugacity_posSemidef q hH
  have hEigen (i : A) : hS.isHermitian.eigenvalues i ≤ z :=
    scatteringWeightedFugacity_eigenvalues_le (fun k ↦ (hq k).1.le) hK hH hqz i
  have hTrace := scatteringTracePow_nonneg_le hS hEigen n
  have hTraceUpper : ((S ^ (n + 1)).trace).re ≤ z ^ n * U := hTrace.2.trans
    (mul_le_mul_of_nonneg_left ((trace_scatteringWeightedFugacity_le (fun k ↦ (hq k).1.le) hK).trans hQ)
      (pow_nonneg hz.le _))
  have hPlainTrace : (∑ k : A, q k ^ (n + 1)) ≤ z ^ n * U := by
    calc
      _ ≤ ∑ k : A, z ^ n * q k := by
        apply Finset.sum_le_sum
        intro k _
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq k).1.le (hqz k) n) (hq k).1.le
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hz.le _)
  have hd : ‖d‖ ^ 2 = D * L.val ^ 3 := norm_sq_scatteringFiniteThermalDisplacement L A hA hD
  have hSource := scatteringSourcePow_nonneg_le hS hEigen d (n + 1)
  have hPow : z ^ (n + 1) ≤ z ^ n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hz.le _) hz₁.le
  have hSrcUpper : scatteringMatrixQuadratic (S ^ (n + 1)) d ≤ z ^ n * ‖d‖ ^ 2 :=
    hSource.2.trans (mul_le_mul_of_nonneg_right hPow (sq_nonneg _))
  have hBaseUpper : z ^ (n + 1) * ‖d‖ ^ 2 ≤ z ^ n * ‖d‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
  have hLoop : |(((S ^ (n + 1)).trace).re - ∑ k : A, q k ^ (n + 1)) / (n + 1)| ≤ 2 * (z ^ n * U) := by
    have hSum : 0 ≤ ∑ k : A, q k ^ (n + 1) := Finset.sum_nonneg (fun k _ ↦ pow_nonneg (hq k).1.le _)
    calc
      _ ≤ |((S ^ (n + 1)).trace).re - ∑ k : A, q k ^ (n + 1)| := by
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
        exact div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ _ := abs_le.mpr ⟨by linarith only [hTraceUpper, hPlainTrace, hTrace.1, hSum],
        by linarith only [hTraceUpper, hPlainTrace, hTrace.1, hSum]⟩
  have hOpen : |C * (scatteringMatrixQuadratic (S ^ (n + 1)) d - z ^ (n + 1) * ‖d‖ ^ 2)| ≤
      C * (2 * (z ^ n * ‖d‖ ^ 2)) := by
    have hBase₀ : 0 ≤ z ^ (n + 1) * ‖d‖ ^ 2 := mul_nonneg (pow_nonneg hz.le _) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [hSrcUpper, hBaseUpper, hSource.1, hBase₀],
      by linarith only [hSrcUpper, hBaseUpper, hSource.1, hBase₀]⟩) hC
  change ‖(((S ^ (n + 1)).trace).re - ∑ k : A, q k ^ (n + 1)) / (n + 1) +
    C * (scatteringMatrixQuadratic (S ^ (n + 1)) d - z ^ (n + 1) * ‖d‖ ^ 2)‖ ≤
      (2 * U + 2 * C * (D * L.val ^ 3)) * z ^ n
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans ((add_le_add hLoop hOpen).trans_eq (by rw [hd]; ring))

end
end BoseEinstein


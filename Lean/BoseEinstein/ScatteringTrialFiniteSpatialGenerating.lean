import BoseEinstein.ScatteringTrialFiniteCoefficientBounds
import BoseEinstein.ScatteringTrialSpatialCoefficientLimit

/-!
# The finite physical generating functional as a normalized loop and chain series
-/

namespace BoseEinstein

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix BigOperators ComplexOrder InnerProductSpace
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition
open private norm_sq_scatteringFiniteThermalDisplacement from BoseEinstein.ScatteringTrialPhysicalFredholmSourceSeries
open private scatteringMatrixLin_one from BoseEinstein.ScatteringTrialFiniteGaussianLaplace

noncomputable section

/-- The normalized finite trace and open-chain coefficients at length
`n+1`. The unweighted terms subtract the total list intensity. -/
def scatteringFiniteSpatialLogTerm (L : SideLength) (A : Finset Mode)
    (β m D : ℝ) {g : Torus L → ℝ≥0∞} (hg : Measurable g) (n : ℕ) : ℝ :=
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let z := Real.exp (-(β * m))
  let S := scatteringWeightedFugacity q (scatteringFourierWeight L A
    (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self))
  let d := (toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)
  (((S ^ (n + 1)).trace).re - ∑ k : A, q k ^ (n + 1)) / (n + 1) +
    ((1 - z) ^ 2 / z) * (scatteringMatrixQuadratic (S ^ (n + 1)) d - z ^ (n + 1) * ‖d‖ ^ 2)

private theorem hasSum_finiteUnweighted_loop {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i, q i < 1) :
    HasSum (fun n : ℕ ↦ (∑ i, q i ^ (n + 1)) / (n + 1))
      (-Real.log (1 - diagonal (fun i ↦ (q i : ℂ))).det.re) := by
  have he : (1 - diagonal (fun i ↦ (q i : ℂ))).det =
      Complex.ofReal (∏ i : ι, (1 - q i)) := by
    rw [← diagonal_one, diagonal_sub, det_diagonal, Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun _ _ ↦ by rw [Complex.ofReal_sub, Complex.ofReal_one])
  rw [he, Complex.ofReal_re, Real.log_prod (fun i _ ↦ (sub_pos.mpr (hq₁ i)).ne'),
    ← Finset.sum_neg_distrib]
  exact (hasSum_sum (s := Finset.univ) (fun i _ ↦
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg (hq₀ i)]; exact hq₁ i))).congr_fun
      (fun n ↦ Finset.sum_div _ _ _)

private theorem tsum_finiteNormalized_open (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    let q (k : A) := massiveIdealModeWeight L β m k.val
    let z := Real.exp (-(β * m))
    let K := scatteringFourierWeight L A
      (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self)
    let S := scatteringWeightedFugacity q K
    let d := (toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)
    HasSum (fun n : ℕ ↦ ((1 - z) ^ 2 / z) *
      (scatteringMatrixQuadratic (S ^ (n + 1)) d - z ^ (n + 1) * ‖d‖ ^ 2))
      (-scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d) := by
  intro q z K S d
  let Δ := 1 - z
  let C := Δ ^ 2 / z
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hΔ : Δ ≠ 0 := (sub_pos.mpr hz₁).ne'
  let f (n : ℕ) := C * scatteringMatrixQuadratic (S ^ n) d
  let b (n : ℕ) := C * (z ^ (n + 1) * ‖d‖ ^ 2)
  have hF : HasSum f (Δ / z * ‖d‖ ^ 2 - scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d) := by
    have h := hasSum_scatteringFiniteThermal_openSource L A hA hβ hm hD hg hg₁
    rw [← norm_sq_scatteringFiniteThermalDisplacement L A hA hD] at h
    exact h
  have hf0 : f 0 = C * ‖d‖ ^ 2 := by
    dsimp only [f]
    rw [pow_zero, scatteringMatrixQuadratic, scatteringMatrixLin_one]
    exact congrArg (C * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) d)
  have hShift : Summable (fun n ↦ f (n + 1)) :=
    (summable_nat_add_iff 1).mpr hF.summable
  have hT : (∑' n, f (n + 1)) =
      Δ / z * ‖d‖ ^ 2 - scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d - C * ‖d‖ ^ 2 := by
    have hh := hF.summable.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, hf0, hF.tsum_eq] at hh
    linarith
  have hB : HasSum b (C * z * (1 - z)⁻¹ * ‖d‖ ^ 2) := by
    have h := ((hasSum_geometric_of_lt_one hz.le hz₁).mul_left (C * z)).mul_right (‖d‖ ^ 2)
    exact h.congr_fun (fun n ↦ by dsimp only [b]; rw [pow_succ']; ring)
  have hEnd : Δ / z * ‖d‖ ^ 2 - C * ‖d‖ ^ 2 - C * z * (1 - z)⁻¹ * ‖d‖ ^ 2 = 0 := by
    dsimp only [C]
    change _ - _ - Δ ^ 2 / z * z * Δ⁻¹ * ‖d‖ ^ 2 = _
    field_simp [hz.ne', hΔ]
    dsimp only [Δ]
    ring
  have hComb := (hShift.hasSum.sub hB)
  rw [hT] at hComb
  have he : Δ / z * ‖d‖ ^ 2 - scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d -
      C * ‖d‖ ^ 2 - C * z * (1 - z)⁻¹ * ‖d‖ ^ 2 =
      -scatteringGaussianSource K (scatteringThermalNoiseMatrix q) d := by linarith only [hEnd]
  rw [he] at hComb
  exact hComb.congr_fun (fun n ↦ by dsimp only [f, b]; rw [mul_sub])

/-- The actual finite Weyl position generating functional is the
exponential of the exact normalized loop-and-chain coefficient sum. -/
theorem lintegral_weylDisplacedThermalTruncatedPosition_eq_exp_logSeries (L : SideLength)
    (A : Finset Mode) (hA : (0 : Mode) ∈ A) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalTruncatedPosition L hβ hm D A) =
      ENNReal.ofReal (Real.exp (∑' n, scatteringFiniteSpatialLogTerm L A β m D hg n)) := by
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let z := Real.exp (-(β * m))
  let K := scatteringFourierWeight L A
    (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  let S := scatteringWeightedFugacity q K
  let d := (toLp 2 (scatteringFiniteThermalDisplacement L A D) : EuclideanSpace ℂ A)
  let T := scatteringThermalNoiseMatrix q
  let M := scatteringGaussianPrecision K T
  let Q := diagonal (fun k ↦ (q k : ℂ))
  have hq (k : A) := scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val
  have hK : K.PosSemidef :=
    scatteringFourierWeight_posSemidef L A (measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  have hM := scatteringGaussianPrecision_posDef (T := T) hK
  have hMpos : 0 < M.det.re := (Complex.pos_iff.mp hM.det_pos).1
  have hQ : (1 - Q).PosDef := by
    change (1 - diagonal (fun k ↦ (q k : ℂ))).PosDef
    rw [← diagonal_one, diagonal_sub]
    apply Matrix.posDef_diagonal_iff.mpr
    intro k
    change 0 < (1 : ℂ) - (q k : ℂ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.pos_iff.mpr ⟨sub_pos.mpr (hq k).2, rfl⟩
  have hQpos : 0 < (1 - Q).det.re := (Complex.pos_iff.mp hQ.det_pos).1
  have hRatio : (1 - S).det.re = (1 - Q).det.re * M.det.re := by
    have hh := congrArg Complex.re
      (scatteringGaussianPrecision_det_normalization (fun k ↦ (hq k).1.le) (fun k ↦ (hq k).2) K)
    change (1 - S).det.re = ((1 - Q).det * M.det).re
      at hh
    rw [Complex.mul_re, show (1 - Q).det.im = 0 from (Complex.pos_iff.mp hQ.det_pos).2.symm,
      zero_mul, sub_zero] at hh
    exact hh
  have hL := (hasSum_scatteringFiniteThermal_loopTrace L A hβ hm hg hg₁).sub
    (hasSum_finiteUnweighted_loop q (fun k ↦ (hq k).1.le) (fun k ↦ (hq k).2))
  have hO := tsum_finiteNormalized_open L A hA hβ hm hD hg hg₁
  have hSum : HasSum (scatteringFiniteSpatialLogTerm L A β m D hg)
      (-Real.log (1 - S).det.re - -Real.log (1 - Q).det.re -
        scatteringGaussianSource K T d) := by
    have h := hL.add hO
    refine h.congr_fun (fun n ↦ ?_)
    dsimp only [scatteringFiniteSpatialLogTerm]
    rw [sub_div]
  rw [lintegral_weylDisplacedThermalTruncatedPosition_determinant L A hA hβ hm hD hg hg₁, hSum.tsum_eq,
    hRatio, Real.log_mul hQpos.ne' hMpos.ne']
  have he : -(Real.log (1 - Q).det.re + Real.log M.det.re) - -Real.log (1 - Q).det.re -
      scatteringGaussianSource K T d = -Real.log M.det.re + -scatteringGaussianSource K T d := by ring
  rw [he, Real.exp_add, Real.exp_neg (Real.log M.det.re), Real.exp_log hMpos]

end
end BoseEinstein


import BoseEinstein.FreeEndpointKernel
import BoseEinstein.IdealAnnulusPartition
import BoseEinstein.ScatteringTrialFiniteModeAmplitude

/-!
# Fourier action of the wrapped physical heat kernel
-/

namespace BoseEinstein

open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators ComplexConjugate

noncomputable section

private theorem integral_wrappedGaussianPDF_mul_fourier (L : SideLength) {v : ℝ≥0}
    (hv : 0 < v) (k : ℤ) :
    (∫ y : AddCircle L.val, (wrappedGaussianPDF L v y).toReal * (fourier k y : ℂ)) =
      Complex.exp ((-(v : ℝ) * (2 * Real.pi * (k : ℝ) / L.val) ^ 2 / 2 : ℝ) : ℂ) := by
  let μ := gaussianReal 0 v
  let ν := (volume : Measure (AddCircle L.val))
  let K := wrappedGaussianPDF L v
  let a := 2 * Real.pi * (k : ℝ) / L.val
  let χ (x : AddCircle L.val) : ℂ := fourier k x
  have hχ : Measurable χ := (fourier k).continuous.measurable
  have hf : ∀ᵐ y ∂ν, K y < ∞ := by
    obtain ⟨C, _, hC⟩ := wrappedGaussianPDF_bounded L hv
    exact Filter.Eventually.of_forall (fun y ↦ (hC y).trans_lt ENNReal.ofReal_lt_top)
  have hD := integral_withDensity_eq_integral_toReal_smul (measurable_wrappedGaussianPDF L v) hf χ
  change (∫ y, (K y).toReal * χ y ∂ν) = _
  simp only [Complex.real_smul] at hD
  rw [← hD, ← map_gaussianReal_torusCoordinate L hv,
    integral_map AddCircle.measurable_mk'.aemeasurable hχ.aestronglyMeasurable]
  have hChar (x : ℝ) : χ (x : AddCircle L.val) = Complex.exp ((↑(x * a) : ℂ) * Complex.I) := by
    rw [show χ (x : AddCircle L.val) = fourier k (x : AddCircle L.val) from rfl, fourier_coe_apply]
    congr 1
    push_cast
    dsimp only [a]
    push_cast
    ring
  simp_rw [hChar]
  change (∫ x, Complex.exp ((↑(x * a) : ℂ) * Complex.I) ∂μ) =
    Complex.exp ((-(v : ℝ) * a ^ 2 / 2 : ℝ) : ℂ)
  calc
    _ = charFun μ a := by simp [charFun_apply_real, mul_comm (↑a : ℂ)]
    _ = _ := by rw [charFun_gaussianReal]; push_cast; congr 1; ring

private theorem integral_wrappedGaussianPDF_sub_mul_fourier (L : SideLength) {v : ℝ≥0}
    (hv : 0 < v) (k : ℤ) (x : AddCircle L.val) :
    (∫ y : AddCircle L.val, (wrappedGaussianPDF L v (y - x)).toReal * (fourier k y : ℂ)) =
      fourier k x * Complex.exp ((-(v : ℝ) * (2 * Real.pi * (k : ℝ) / L.val) ^ 2 / 2 : ℝ) : ℂ) := by
  let ν := (volume : Measure (AddCircle L.val))
  let K := wrappedGaussianPDF L v
  let _ := circleVolume_isAddHaarMeasure L
  let f (y : AddCircle L.val) : ℂ := (K y).toReal * (fourier k y : ℂ)
  have h : (fun y : AddCircle L.val ↦ (K (y - x)).toReal * (fourier k y : ℂ)) =
      fun y ↦ (fourier k x : ℂ) * f (y - x) := by
    funext y
    have he : (fourier k y : ℂ) = fourier k x * fourier k (y - x) := by
      conv_lhs => rw [show y = x + (y - x) by abel]
      simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    unfold f
    rw [he]
    ring
  rw [show (fun y : AddCircle L.val ↦ (wrappedGaussianPDF L v (y - x)).toReal * (fourier k y : ℂ)) = _ from h,
    integral_const_mul]
  have hShift : (∫ y, f (y - x) ∂ν) = ∫ y, f y ∂ν := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := ν) f (-x)
  rw [hShift, integral_wrappedGaussianPDF_mul_fourier L hv k]


/-- Each normalized plane wave is an eigenfunction of the physical
wrapped heat kernel with its exact kinetic multiplier. -/
theorem integral_freeTorusHeatKernel_mul_planeWave (L : SideLength) {t : ℝ} (ht : 0 < t)
    (k : Mode) (x : Torus L) :
    (∫ y, (freeTorusHeatKernel L t x y).toReal * planeWave L k y) =
      (Real.exp (-t * momentumNorm L k ^ 2) : ℂ) * planeWave L k x := by
  let v := (2 * t).toNNReal
  let c : ℂ := (Real.sqrt (L.val ^ 3) : ℂ)⁻¹
  let F (j : Fin 3) (y : AddCircle L.val) : ℂ :=
    (wrappedGaussianPDF L v (y - x j)).toReal * (fourier (k j) y : ℂ)
  have hv : 0 < v := Real.toNNReal_pos.mpr (show 0 < 2 * t by positivity)
  have hTerm (y : Torus L) :
      (freeTorusHeatKernel L t x y).toReal * planeWave L k y = c * ∏ j, F j (y j) := by
    rw [freeTorusHeatKernel, ENNReal.toReal_prod, planeWave, Complex.ofReal_prod, mul_left_comm,
      ← Finset.prod_mul_distrib]
  simp_rw [hTerm]
  rw [integral_const_mul]
  change c * (∫ y : Torus L, ∏ j, F j (y j)
    ∂Measure.pi (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))) = _
  rw [integral_fintype_prod_eq_prod F]
  have hi (j : Fin 3) :
      (∫ y, F j y) = fourier (k j) (x j) * Complex.exp
        ((-t * (2 * Real.pi * (k j : ℝ) / L.val) ^ 2 : ℝ) : ℂ) := by
    rw [integral_wrappedGaussianPDF_sub_mul_fourier L hv (k j) (x j)]
    congr 2
    rw [show (v : ℝ) = 2 * t from Real.coe_toNNReal _ (by positivity)]
    ring
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, planeWave]
  have hSum : (∑ j : Fin 3, (-t * (2 * Real.pi * (k j : ℝ) / L.val) ^ 2 : ℝ)) =
      -t * momentumNorm L k ^ 2 := by
    rw [momentumNorm_sq_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  have hS : (∑ j : Fin 3, ((-t * (2 * Real.pi * (k j : ℝ) / L.val) ^ 2 : ℝ) : ℂ)) =
      ((-t * momentumNorm L k ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm.trans (congrArg Complex.ofReal hSum)
  rw [hS, ← Complex.ofReal_exp]
  change c * ((∏ j, fourier (k j) (x j)) * (Real.exp _ : ℂ)) =
    (Real.exp _ : ℂ) * (c * ∏ j, fourier (k j) (x j))
  ring

/-- The mass-damped physical heat kernel has exactly the fugacities of
the displaced thermal state on its Fourier eigenvectors. -/
theorem integral_massiveFreeTorusHeatKernel_mul_planeWave (L : SideLength)
    {β : ℝ} (hβ : 0 < β) (m : ℝ) (k : Mode) (x : Torus L) :
    (∫ y, (Real.exp (-(β * m)) : ℂ) *
      ((freeTorusHeatKernel L (rescaledKineticCoefficient * β) x y).toReal * planeWave L k y)) =
      (massiveIdealModeWeight L β m k : ℂ) * planeWave L k x := by
  rw [integral_const_mul, integral_freeTorusHeatKernel_mul_planeWave L
    (mul_pos rescaledKineticCoefficient_pos hβ), ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add, massiveIdealModeWeight, idealModeGap]
  congr 3
  ring

end
end BoseEinstein


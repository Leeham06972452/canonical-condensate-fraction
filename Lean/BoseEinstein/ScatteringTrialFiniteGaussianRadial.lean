import BoseEinstein.ScatteringTrialConstantModeGenerating
import BoseEinstein.ScatteringTrialFiniteCoherent
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Standard circular Gaussians on a finite complex Hilbert space
-/

namespace BoseEinstein

open MeasureTheory MeasureTheory.Measure Set WithLp
open scoped ENNReal NNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder Matrix
open private integral_shifted_scaled_complex_gaussian from BoseEinstein.ScatteringTrialConstantModeGenerating

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Independent standard circular complex Gaussian coordinates. -/
def scatteringStandardGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi (fun _ : ι ↦ numberStateHusimiMeasure 0)

private theorem scatteringStandardGaussian_eq_density :
    scatteringStandardGaussian ι = (volume : Measure (ι → ℂ)).withDensity
      (fun z ↦ ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι *
        Real.exp (-‖(toLp 2 z : EuclideanSpace ℂ ι)‖ ^ 2))) := by
  let f (z : ℂ) := ENNReal.ofReal (numberStateHusimiDensity 0 z)
  have hf : Measurable f := (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal
  let (_ : ι) : SigmaFinite (volume.withDensity f) :=
    inferInstanceAs (SigmaFinite (numberStateHusimiMeasure 0))
  rw [scatteringStandardGaussian]
  change (Measure.pi fun _ : ι ↦ volume.withDensity f) = _
  rw [prodMeasure_withDensity_eq (fun _ : ι ↦ volume) (fun _ ↦ f) (fun _ ↦ hf), ← volume_pi]
  congr 1
  funext z
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [f, numberStateHusimiDensity, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_eq_mul_inv]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr Real.pi_pos.le)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_comm]

private def scatteringEuclideanCoordinateVolume (ι : Type*) [Fintype ι] :
    Measure (EuclideanSpace ℂ ι) :=
  (volume : Measure (ι → ℂ)).map (MeasurableEquiv.toLp 2 (ι → ℂ))

private instance : IsAddHaarMeasure (scatteringEuclideanCoordinateVolume ι) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.isAddHaarMeasure_map volume

private theorem scatteringEuclideanCoordinateVolume_eq_smul :
    ∃ c : ℝ≥0, scatteringEuclideanCoordinateVolume ι = c • (volume : Measure (EuclideanSpace ℂ ι)) := by
  exact ⟨_, isAddLeftInvariant_eq_smul_of_regular _ _⟩

private def scatteringRealIsometry (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

private theorem measurePreserving_scatteringEuclideanCoordinateVolume
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    MeasurePreserving U (scatteringEuclideanCoordinateVolume ι) (scatteringEuclideanCoordinateVolume ι) := by
  obtain ⟨c, hc⟩ := scatteringEuclideanCoordinateVolume_eq_smul (ι := ι)
  rw [hc]
  exact (scatteringRealIsometry U).measurePreserving.smul_measure c

/-- The finite thermal Gaussian consists of independent scalings of
standard circular coordinates. -/
theorem scatteringFiniteModeCoherentLaw_eq_map_standard (q : ι → ℝ) :
    scatteringFiniteModeCoherentLaw q = (scatteringStandardGaussian ι).map
      (fun z i ↦ Real.sqrt (q i / (1 - q i)) • z i) := by
  let (i : ι) : SigmaFinite ((numberStateHusimiMeasure 0).map
      (fun z : ℂ ↦ Real.sqrt (q i / (1 - q i)) • z)) :=
    inferInstanceAs (SigmaFinite (scatteringModeCoherentLaw (q i)))
  have h (i : ι) : Measurable (fun z : ℂ ↦ Real.sqrt (q i / (1 - q i)) • z) := by fun_prop
  exact (Measure.pi_map_pi (fun i ↦ (h i).aemeasurable)).symm

private theorem lintegral_complex_gaussian {a : ℝ} (ha : 0 < a) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a * ‖z‖ ^ 2))) =
      ENNReal.ofReal (Real.pi / a) := by
  have h : (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a := by
    simpa only [add_zero, div_eq_mul_inv, mul_comm] using integral_shifted_scaled_complex_gaussian a ha 0
  have hint : Integrable (fun z : ℂ ↦ Real.exp (-a * ‖z‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), h]


section Positive

variable [DecidableEq ι]

/-- The real quadratic form of a complex square matrix in orthonormal coordinates. -/
def scatteringMatrixQuadratic (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  (⟪x, M.toEuclideanLin x⟫_ℂ).re

private theorem continuous_scatteringMatrixQuadratic (M : Matrix ι ι ℂ) :
    Continuous (scatteringMatrixQuadratic M) := by
  unfold scatteringMatrixQuadratic
  exact Complex.continuous_re.comp (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional)

private theorem scatteringMatrixQuadratic_eigenvectorBasis
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : EuclideanSpace ℂ ι) :
    scatteringMatrixQuadratic M (hM.eigenvectorBasis.repr.symm x) =
      ∑ i, hM.eigenvalues i * ‖ofLp x i‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  let y : EuclideanSpace ℂ ι := toLp 2 (fun i ↦ (hM.eigenvalues i : ℂ) • ofLp x i)
  have hb (i : ι) : M.toEuclideanLin (b i) = (hM.eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective 2
    funext j
    have h := congrFun (hM.mulVec_eigenvectorBasis i) j
    change (M *ᵥ ofLp (b i)) j = (hM.eigenvalues i : ℂ) * ofLp (b i) j
    exact h.trans Complex.real_smul
  have hMy : M.toEuclideanLin (b.repr.symm x) = b.repr.symm y := by
    rw [← b.sum_repr_symm x, ← b.sum_repr_symm y, _root_.map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul, hb i, smul_smul, mul_comm]; rfl)
  unfold scatteringMatrixQuadratic
  rw [hMy, b.repr.symm.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((hM.eigenvalues i : ℂ) * ofLp x i) * conj (ofLp x i)).re = _
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem lintegral_scatteringMatrixQuadratic_diagonal
    {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    (∫⁻ x : EuclideanSpace ℂ ι, ENNReal.ofReal (Real.exp (-scatteringMatrixQuadratic M x))
      ∂scatteringEuclideanCoordinateVolume ι) =
      ENNReal.ofReal (∏ i, Real.pi / hM.1.eigenvalues i) := by
  let F (x : EuclideanSpace ℂ ι) := ENNReal.ofReal (Real.exp (-scatteringMatrixQuadratic M x))
  let U := hM.1.eigenvectorBasis.repr.symm
  have hF : Measurable F :=
    ((continuous_scatteringMatrixQuadratic M).neg.rexp.measurable).ennreal_ofReal
  have hU := (measurePreserving_scatteringEuclideanCoordinateVolume U).lintegral_comp hF
  change (∫⁻ x, F x ∂scatteringEuclideanCoordinateVolume ι) = _
  have hFU : Measurable (fun x ↦ F (U x)) := hF.comp U.continuous.measurable
  rw [← hU, scatteringEuclideanCoordinateVolume,
    lintegral_map hFU (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable]
  have hTerm (z : ι → ℂ) : F (U (toLp 2 z)) =
      ∏ i, ENNReal.ofReal (Real.exp (-(hM.1.eigenvalues i) * ‖z i‖ ^ 2)) := by
    dsimp only [F, U]
    rw [scatteringMatrixQuadratic_eigenvectorBasis, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    exact Finset.prod_congr rfl (fun _ _ ↦ by rw [neg_mul])
  simp_rw [MeasurableEquiv.coe_toLp, hTerm]
  rw [volume_pi, lintegral_fintype_prod_ennreal _
    (fun i z ↦ ENNReal.ofReal (Real.exp (-(hM.1.eigenvalues i) * ‖z‖ ^ 2)))]
  · simp_rw [lintegral_complex_gaussian (hM.eigenvalues_pos _)]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg Real.pi_pos.le
      (hM.eigenvalues_pos i).le)).symm
  · intro i
    fun_prop

/-- Exact finite complex Gaussian integral after completion of the square.
The determinant is positive and real by Hermitian positive definiteness. -/
theorem lintegral_scatteringStandardGaussian_completedSquare
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (w : EuclideanSpace ℂ ι) (r : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-r - scatteringMatrixQuadratic M (toLp 2 z + w) +
      ‖(toLp 2 z : EuclideanSpace ℂ ι)‖ ^ 2)) ∂scatteringStandardGaussian ι) =
      ENNReal.ofReal ((M.det.re)⁻¹ * Real.exp (-r)) := by
  let F (x : EuclideanSpace ℂ ι) := ENNReal.ofReal (Real.exp (-scatteringMatrixQuadratic M x))
  let c := ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-r))
  have hF : Measurable F :=
    ((continuous_scatteringMatrixQuadratic M).neg.rexp.measurable).ennreal_ofReal
  have hInt : (∫⁻ z : ι → ℂ, F (toLp 2 z + w)) =
      ∫⁻ x, F x ∂scatteringEuclideanCoordinateVolume ι := by
    calc
      _ = ∫⁻ x, F (x + w) ∂scatteringEuclideanCoordinateVolume ι :=
        (lintegral_map (hF.comp (continuous_id.add continuous_const).measurable)
          (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable).symm
      _ = _ := lintegral_add_right_eq_self F w
  have hg (z : ι → ℂ) :
      ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-‖(toLp 2 z : EuclideanSpace ℂ ι)‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-r - scatteringMatrixQuadratic M (toLp 2 z + w) +
          ‖(toLp 2 z : EuclideanSpace ℂ ι)‖ ^ 2)) = c * F (toLp 2 z + w) := by
    dsimp only [c, F]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [scatteringStandardGaussian_eq_density, lintegral_withDensity_eq_lintegral_mul]
  · simp_rw [Pi.mul_apply, hg]
    have hx : Measurable (fun z : ι → ℂ ↦ F (toLp 2 z + w)) :=
      hF.comp ((continuous_id.add continuous_const).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.continuous).measurable
    rw [lintegral_const_mul _ hx, hInt, lintegral_scatteringMatrixQuadratic_diagonal hM]
    change ENNReal.ofReal _ * ENNReal.ofReal _ = _
    let e := hM.1.eigenvalues
    have hdet : M.det = ((∏ i, e i : ℝ) : ℂ) :=
      hM.1.det_eq_prod_eigenvalues.trans (map_prod Complex.ofRealHom e Finset.univ).symm
    have hdetRe : M.det.re = ∏ i, e i := (congrArg Complex.re hdet).trans (Complex.ofReal_re _)
    rw [← ENNReal.ofReal_mul (by positivity), hdetRe]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_mul_inv, inv_pow]
    let a := Real.pi ^ Fintype.card ι
    let b := Real.exp (-r)
    let d := (∏ i, e i)⁻¹
    change a⁻¹ * b * (a * d) = d * b
    calc
      _ = (a⁻¹ * a) * (d * b) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
  · exact (measurable_const.mul ((Real.continuous_exp.comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.continuous.norm.pow 2).neg)).measurable)).ennreal_ofReal
  · exact (Real.continuous_exp.comp
      (((continuous_const.sub ((continuous_scatteringMatrixQuadratic M).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.continuous.add continuous_const))).add
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.continuous.norm.pow 2)))).measurable.ennreal_ofReal

end Positive

end
end BoseEinstein


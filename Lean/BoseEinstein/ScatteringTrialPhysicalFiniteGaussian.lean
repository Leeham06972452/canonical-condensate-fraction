import BoseEinstein.ScatteringTrialFiniteGaussianLaplace
import BoseEinstein.ScatteringTrialGaussianGenerating
import BoseEinstein.OpenCycleMagnitude
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The finite Gaussian determinant for physical torus Fourier modes
-/

namespace BoseEinstein

open MeasureTheory Filter Set WithLp
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder Matrix
open private norm_planeWave from BoseEinstein.OpenCycleMagnitude
open private torus_volume_univ from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

private def weightedPlaneWave (L : SideLength) (a : Torus L → ℝ≥0∞) (k : Mode) (x : Torus L) : ℂ :=
  (Real.sqrt (a x).toReal : ℂ) * planeWave L k x

private theorem measurable_weightedPlaneWave (L : SideLength) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (k : Mode) : Measurable (weightedPlaneWave L a k) := by
  have hp : Continuous (planeWave L k) := continuous_const.mul
    (continuous_finsetProd _ (fun j _ ↦ (fourier (k j)).continuous.comp (continuous_apply j)))
  exact (Complex.continuous_ofReal.measurable.comp ha.ennreal_toReal.sqrt).mul hp.measurable

private theorem memLp_weightedPlaneWave (L : SideLength) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (k : Mode) :
    MemLp (weightedPlaneWave L a k) 2 (volume : Measure (Torus L)) := by
  let : IsFiniteMeasure (volume : Measure (Torus L)) :=
    ⟨by rw [torus_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  apply MemLp.of_bound (measurable_weightedPlaneWave L ha k).aestronglyMeasurable
    (Real.sqrt (L.val ^ 3))⁻¹
  filter_upwards with x
  rw [weightedPlaneWave, norm_mul, norm_planeWave, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (ha₁ x)
  rw [ENNReal.toReal_one] at h
  exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

private def weightedPlaneOrbital (L : SideLength) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (k : Mode) : ScatteringTorusOrbital L :=
  (memLp_weightedPlaneWave L ha ha₁ k).toLp (weightedPlaneWave L a k)

/-- The compression of the pointwise test multiplier to the retained
physical plane waves. -/
def scatteringFourierWeight (L : SideLength) (A : Finset Mode) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) : Matrix A A ℂ :=
  Matrix.gram ℂ (fun k : A ↦ weightedPlaneOrbital L ha ha₁ k.val)

theorem scatteringFourierWeight_posSemidef (L : SideLength) (A : Finset Mode) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) : (scatteringFourierWeight L A ha ha₁).PosSemidef :=
  Matrix.posSemidef_gram _ _

private theorem ae_weightedPlaneOrbital_sum (L : SideLength) (A : Finset Mode) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (z : A → ℂ) :
    (∑ k, z k • weightedPlaneOrbital L ha ha₁ (k : A).val : ScatteringTorusOrbital L) =ᵐ[volume]
      fun x ↦ (Real.sqrt (a x).toReal : ℂ) * scatteringFiniteModeAmplitude L A z x := by
  let v (k : A) := weightedPlaneOrbital L ha ha₁ k.val
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : A ↦ z k • v k),
    ae_all_iff.mpr (fun k : A ↦ Lp.coeFn_smul (z k) (v k)),
    ae_all_iff.mpr (fun k : A ↦ (memLp_weightedPlaneWave L ha ha₁ k.val).coeFn_toLp)]
    with x hx hs hv
  rw [show (∑ k, z k • v k : ScatteringTorusOrbital L) x = _ from hx,
    scatteringFiniteModeAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hs k, Pi.smul_apply, show v k x = weightedPlaneWave L a k.val x from hv k,
    weightedPlaneWave, smul_eq_mul]
  ring

/-- The finite Gram quadratic is exactly the weighted spatial intensity
of the truncated physical field. -/
theorem scatteringMatrixQuadratic_fourierWeight (L : SideLength) (A : Finset Mode)
    {a : Torus L → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (z : A → ℂ) :
    scatteringMatrixQuadratic (scatteringFourierWeight L A ha ha₁) (toLp 2 z) =
      (∫⁻ x, a x * ENNReal.ofReal (‖scatteringFiniteModeAmplitude L A z x‖ ^ 2)).toReal := by
  let v (k : A) := weightedPlaneOrbital L ha ha₁ k.val
  let u : ScatteringTorusOrbital L := ∑ k, z k • v k
  have hQ : scatteringMatrixQuadratic (scatteringFourierWeight L A ha ha₁) (toLp 2 z) = ‖u‖ ^ 2 := by
    unfold scatteringMatrixQuadratic
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (star z ⬝ᵥ (Matrix.gram ℂ v) *ᵥ z).re = ‖u‖ ^ 2
    rw [Matrix.star_dotProduct_gram_mulVec]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hQ]
  have hUF : (fun x ↦ ENNReal.ofReal (‖u x‖ ^ 2)) =ᵐ[volume]
      fun x ↦ a x * ENNReal.ofReal (‖scatteringFiniteModeAmplitude L A z x‖ ^ 2) := by
    filter_upwards [ae_weightedPlaneOrbital_sum L A ha ha₁ z] with x hx
    rw [show u x = _ from hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((ha₁ x).trans_lt ENNReal.one_lt_top).ne]
  rw [← lintegral_congr_ae hUF, ← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_lp_norm_sq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Standard-coordinate noise map for the physical Bose variances. -/
def scatteringThermalNoiseMatrix (q : ι → ℝ) [DecidableEq ι] : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (q i / (1 - q i)) : ℂ))

private theorem scatteringThermalNoiseMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (z : ι → ℂ) :
    (scatteringThermalNoiseMatrix q).toEuclideanLin (toLp 2 z) =
      toLp 2 (fun i ↦ Real.sqrt (q i / (1 - q i)) • z i) := by
  apply ofLp_injective 2
  funext i
  change (Matrix.diagonal (fun i ↦ (Real.sqrt (q i / (1 - q i)) : ℂ)) *ᵥ z) i = _
  rw [Matrix.mulVec_diagonal]
  exact Complex.real_smul.symm

/-- Gaussian integration for every measurable weighted position test
at any finite collection of physical torus modes. -/
theorem lintegral_scatteringFinitePhysicalGaussian_weight (L : SideLength) (A : Finset Mode)
    {a : Torus L → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1)
    (q : A → ℝ) (d : A → ℂ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-(∫⁻ x, a x *
      ENNReal.ofReal (‖scatteringFiniteModeAmplitude L A (d + z) x‖ ^ 2)).toReal))
      ∂scatteringFiniteModeCoherentLaw q) =
      ENNReal.ofReal (((scatteringGaussianPrecision (scatteringFourierWeight L A ha ha₁)
        (scatteringThermalNoiseMatrix q)).det.re)⁻¹ *
        Real.exp (-scatteringGaussianSource (scatteringFourierWeight L A ha ha₁)
          (scatteringThermalNoiseMatrix q) (toLp 2 d))) := by
  let K := scatteringFourierWeight L A ha ha₁
  let T := scatteringThermalNoiseMatrix q
  let F (z : A → ℂ) := ENNReal.ofReal (Real.exp (-scatteringMatrixQuadratic K (toLp 2 (d + z))))
  have hF : Measurable F := by
    have hK : Continuous (fun z : EuclideanSpace ℂ A ↦ scatteringMatrixQuadratic K z) := by
      unfold scatteringMatrixQuadratic
      exact Complex.continuous_re.comp (continuous_id.inner K.toEuclideanLin.continuous_of_finiteDimensional)
    exact ((hK.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℂ)).symm.continuous.comp
      (continuous_const.add continuous_id))).neg.rexp.measurable).ennreal_ofReal
  have hg : Measurable (fun (z : A → ℂ) i ↦ Real.sqrt (q i / (1 - q i)) • z i) := by fun_prop
  simp_rw [← scatteringMatrixQuadratic_fourierWeight L A ha ha₁]
  change (∫⁻ z, F z ∂scatteringFiniteModeCoherentLaw q) = _
  rw [scatteringFiniteModeCoherentLaw_eq_map_standard, lintegral_map hF hg]
  refine (lintegral_congr (fun z ↦ ?_)).trans
    (lintegral_scatteringStandardGaussian_quadratic (T := T) (scatteringFourierWeight_posSemidef L A ha ha₁) (toLp 2 d))
  unfold F
  rw [scatteringThermalNoiseMatrix_apply q z]
  rfl

end
end BoseEinstein


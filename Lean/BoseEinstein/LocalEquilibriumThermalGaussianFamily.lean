import BoseEinstein.ThermalCovarianceFourier
import BoseEinstein.CircularGaussianQuartic
import BoseEinstein.IdealDispersionPressure
import BoseEinstein.LocalStateWeylSpatialAverage
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Process.Kolmogorov

/-!
# Stationary finite-dimensional thermal Gaussian laws

The spectral representation realizes the covariance of each real component
as a real Gram matrix. Two independent copies give the complex field law.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace MeasureTheory NNReal Topology

noncomputable section

local instance : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ

/-- The physical spectral density for one real component of the complex field. -/
def thermalComponentDensity (β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  boseOccupation (continuumIdealGap β 0 p) / (2 * (2 * Real.pi) ^ 3)

/-- The spectral measure of the real or imaginary component. -/
def thermalComponentSpectrum (β : ℝ) : Measure (Fin 3 → ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (thermalComponentDensity β p))

private theorem thermalComponentDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (p : Fin 3 → ℝ) :
    0 ≤ thermalComponentDensity β p := by
  have hGap : 0 ≤ continuumIdealGap β 0 p := by
    unfold continuumIdealGap
    exact mul_nonneg hβ (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl)
  exact div_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hGap))) (by positivity)

private theorem measurable_thermalComponentDensity (β : ℝ) : Measurable (thermalComponentDensity β) := by
  unfold thermalComponentDensity boseOccupation
  exact (((Real.continuous_exp.comp (continuous_continuumIdealGap β 0)).measurable.sub_const 1).inv).div_const _

theorem isFiniteMeasure_thermalComponentSpectrum {β : ℝ} (hβ : 0 < β) :
    IsFiniteMeasure (thermalComponentSpectrum β) := by
  have hInt : Integrable (thermalComponentDensity β) :=
    (integral_continuumIdealBose hβ).1.div_const _
  unfold thermalComponentSpectrum
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall (thermalComponentDensity_nonneg hβ.le))]
  exact ENNReal.ofReal_ne_top

private def thermalSpectralPhase (x : Position) (p : Fin 3 → ℝ) : ℂ :=
  Complex.exp ((⟪x, WithLp.toLp 2 p⟫_ℝ : ℂ) * Complex.I)

private theorem thermalSpectralPhase_memLp {β : ℝ} (hβ : 0 < β) (x : Position) :
    MemLp (thermalSpectralPhase x) 2 (thermalComponentSpectrum β) := by
  let _ := isFiniteMeasure_thermalComponentSpectrum hβ
  have hC : Continuous (thermalSpectralPhase x) := by
    unfold thermalSpectralPhase
    fun_prop
  exact (memLp_top_of_bound hC.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le))).mono_exponent le_top

private def thermalSpectralVector {β : ℝ} (hβ : 0 < β) (x : Position) :
    Lp ℂ 2 (thermalComponentSpectrum β) :=
  (thermalSpectralPhase_memLp hβ x).toLp (thermalSpectralPhase x)

/-- The real covariance matrix for the thermal Gaussian at any finite list of positions. -/
def thermalRealCovarianceMatrix {J : Type*} {β : ℝ} (hβ : 0 < β) (x : J → Position) : Matrix J J ℝ :=
  Matrix.gram ℝ (fun j ↦ thermalSpectralVector hβ (x j))

theorem thermalRealCovarianceMatrix_posSemidef {J : Type*} [Finite J] {β : ℝ} (hβ : 0 < β)
    (x : J → Position) : (thermalRealCovarianceMatrix hβ x).PosSemidef := Matrix.posSemidef_gram _ _

private theorem thermalSpectralPhase_inner (x y : Position) (p : Fin 3 → ℝ) :
    ⟪thermalSpectralPhase x p, thermalSpectralPhase y p⟫_ℝ =
      Real.cos ⟪y - x, WithLp.toLp 2 p⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply', thermalSpectralPhase, thermalSpectralPhase]
  rw [← Complex.exp_conj, map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    inner_sub_left]
  have hPhase (a b : ℝ) : (a : ℂ) * -Complex.I + b * Complex.I = ((b : ℂ) - a) * Complex.I := by ring
  rw [hPhase, ← Complex.ofReal_sub]
  exact Complex.exp_ofReal_mul_I_re _

/-- The covariance is half the physical Bose Fourier kernel. Its argument
depends on the difference of the two positions. -/
theorem thermalRealCovarianceMatrix_apply {J : Type*} {β : ℝ} (hβ : 0 < β) (x : J → Position)
    (i j : J) : thermalRealCovarianceMatrix hβ x i j =
      continuumThermalWeylCovariance β (fun p ↦ Real.cos ⟪x j - x i, WithLp.toLp 2 p⟫_ℝ) / 2 := by
  rw [thermalRealCovarianceMatrix, Matrix.gram_apply, L2.inner_def]
  have hInner : (∫ p, ⟪thermalSpectralVector hβ (x i) p, thermalSpectralVector hβ (x j) p⟫_ℝ
      ∂thermalComponentSpectrum β) =
      ∫ p, Real.cos ⟪x j - x i, WithLp.toLp 2 p⟫_ℝ ∂thermalComponentSpectrum β := by
    apply integral_congr_ae
    filter_upwards [(thermalSpectralPhase_memLp hβ (x i)).coeFn_toLp,
      (thermalSpectralPhase_memLp hβ (x j)).coeFn_toLp] with p hi hj
    unfold thermalSpectralVector
    rw [hi, hj, thermalSpectralPhase_inner]
  rw [hInner, thermalComponentSpectrum, integral_withDensity_eq_integral_toReal_smul
    ((measurable_thermalComponentDensity β).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (thermalComponentDensity_nonneg hβ.le _), smul_eq_mul]
  unfold thermalComponentDensity continuumThermalWeylCovariance
  rw [← integral_div, ← integral_div]
  congr 1
  funext p
  ring

/-- Each real component has the centered Gaussian with the spectral Gram covariance. -/
def thermalRealGaussian {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β)
    (x : J → Position) : Measure (EuclideanSpace ℝ J) :=
  multivariateGaussian 0 (thermalRealCovarianceMatrix hβ x)

instance {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : J → Position) :
    IsGaussian (thermalRealGaussian hβ x) := by unfold thermalRealGaussian; infer_instance

theorem integral_id_thermalRealGaussian {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) : (∫ z, z ∂thermalRealGaussian hβ x) = 0 :=
  integral_id_multivariateGaussian

/-- The actual covariance between any two real Gaussian coordinates is the
physical cosine kernel of one real component. -/
theorem covariance_eval_thermalRealGaussian {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (i j : J) :
    cov[fun z ↦ z i, fun z ↦ z j; thermalRealGaussian hβ x] =
      continuumThermalWeylCovariance β (fun p ↦ Real.cos ⟪x j - x i, WithLp.toLp 2 p⟫_ℝ) / 2 := by
  rw [thermalRealGaussian, covariance_eval_multivariateGaussian (thermalRealCovarianceMatrix_posSemidef hβ x),
    thermalRealCovarianceMatrix_apply]

/-- The variance of one real coordinate is half the ideal thermal density. -/
theorem thermalRealCovarianceMatrix_diag {J : Type*} {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (j : J) :
    thermalRealCovarianceMatrix hβ x j j = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) / 2 := by
  rw [thermalRealCovarianceMatrix_apply]
  simp only [sub_self, inner_zero_left, Real.cos_zero, continuumThermalWeylCovariance, mul_one,
    (integral_continuumIdealBose hβ).2]
  have hDen : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  field_simp

/-- Real and imaginary parts are independent copies of the real thermal Gaussian. -/
def thermalComplexGaussian {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β)
    (x : J → Position) : Measure (J → ℂ) :=
  ((thermalRealGaussian hβ x).prod (thermalRealGaussian hβ x)).map
    (fun p j ↦ Complex.mk (p.1 j) (p.2 j))

private theorem continuous_gaussian_realPair {J : Type*} [Fintype J] :
    Continuous (fun (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) j ↦ Complex.mk (p.1 j) (p.2 j)) := by
  refine continuous_pi fun j ↦ ?_
  change Continuous (fun p : EuclideanSpace ℝ J × EuclideanSpace ℝ J ↦
    Complex.equivRealProdCLM.symm (p.1 j, p.2 j))
  fun_prop

private theorem measurable_gaussian_realPair {J : Type*} [Fintype J] :
    Measurable (fun (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) j ↦ Complex.mk (p.1 j) (p.2 j)) :=
  continuous_gaussian_realPair.measurable

instance {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : J → Position) :
    IsProbabilityMeasure (thermalComplexGaussian hβ x) := by
  unfold thermalComplexGaussian
  exact ⟨by rw [Measure.map_apply measurable_gaussian_realPair MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Every point has the exact circular complex Gaussian law with the
massless ideal-gas thermal density as its complex variance. -/
theorem thermalComplexGaussian_map_eval {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (j : J) :
    (thermalComplexGaussian hβ x).map (fun z ↦ z j) =
      circularGaussian (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal := by
  let μ := thermalRealGaussian hβ x
  let F (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) (k : J) := Complex.mk (p.1 k) (p.2 k)
  let E (z : EuclideanSpace ℝ J) := z j
  let b : ℝ≥0 := (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal
  have hF : Measurable F := measurable_gaussian_realPair
  have hE : Measurable E := by unfold E; fun_prop
  have hb : 0 ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) :=
    mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hVar : (thermalRealCovarianceMatrix hβ x j j).toNNReal = b / 2 := by
    apply NNReal.eq
    rw [thermalRealCovarianceMatrix_diag, Real.toNNReal_of_nonneg (by positivity :
      0 ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) / 2)]
    simp only [NNReal.coe_div, NNReal.coe_ofNat, b, Real.toNNReal_of_nonneg hb]
    rfl
  have hEval : μ.map E = gaussianReal 0 (b / 2) := by
    have h := (measurePreserving_eval_multivariateGaussian (i := j) (μ := (0 : EuclideanSpace ℝ J))
      (thermalRealCovarianceMatrix_posSemidef hβ x)).map_eq
    simpa only [μ, E, thermalRealGaussian, PiLp.zero_apply, hVar] using h
  have hComp : (fun z : J → ℂ ↦ z j) ∘ F = Complex.equivRealProdCLM.symm ∘ Prod.map E E := by
    funext p
    rfl
  change ((μ.prod μ).map F).map (fun z ↦ z j) = circularGaussian b
  rw [Measure.map_map (measurable_pi_apply j) hF, hComp,
    ← Measure.map_map Complex.equivRealProdCLM.symm.continuous.measurable (hE.prodMap hE),
    ← Measure.map_prod_map μ μ hE hE, hEval, circularGaussian]

/-- A joint phase rotation preserves the complex Gaussian law of every
finite collection of field values. -/
theorem thermalComplexGaussian_map_rotate {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (u : Circle) :
    (thermalComplexGaussian hβ x).map (fun z j ↦ (u : ℂ) * z j) = thermalComplexGaussian hβ x := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (u : ℂ)).1 u.norm_coe
  let F (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) (j : J) := Complex.mk (p.1 j) (p.2 j)
  let U (z : J → ℂ) (j : J) := (u : ℂ) * z j
  let μ := thermalRealGaussian hβ x
  let R := ContinuousLinearMap.rotation (E := EuclideanSpace ℝ J) (-θ)
  have hF : Measurable F := measurable_gaussian_realPair
  have hU : Measurable U := .of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j)
  have hRotation : (μ.prod μ).map R = μ.prod μ :=
    IsGaussian.map_rotation_eq_self (integral_id_thermalRealGaussian hβ x) (-θ)
  have hComm : U ∘ F = F ∘ R := by
    funext p j
    simp only [U, F, R, Function.comp_apply, ← hθ, ContinuousLinearMap.rotation_apply, Real.cos_neg,
      Real.sin_neg, neg_neg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  change ((μ.prod μ).map F).map U = (μ.prod μ).map F
  rw [Measure.map_map hU hF, hComm, ← Measure.map_map hF R.continuous.measurable, hRotation]

/-- Translating every observation point preserves the full complex thermal law. -/
theorem thermalComplexGaussian_translate {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (y : Position) :
    thermalComplexGaussian hβ (fun j ↦ x j + y) = thermalComplexGaussian hβ x := by
  have hCov : thermalRealCovarianceMatrix hβ (fun j ↦ x j + y) = thermalRealCovarianceMatrix hβ x := by
    ext i j
    simp only [thermalRealCovarianceMatrix_apply, add_sub_add_right_eq_sub]
  simp only [thermalComplexGaussian, thermalRealGaussian, hCov]

/-- Restricting the observation points restricts the real Gaussian covariance exactly. -/
theorem measurePreserving_restrict₂_thermalRealGaussian {β : ℝ} (hβ : 0 < β)
    {I J : Finset Position} (hJI : J ⊆ I) :
    MeasurePreserving (EuclideanSpace.restrict₂ hJI)
      (thermalRealGaussian hβ (fun i : I ↦ i.val))
      (thermalRealGaussian hβ (fun j : J ↦ j.val)) := by
  have h := measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (thermalRealCovarianceMatrix_posSemidef hβ (fun i : I ↦ i.val)) hJI
  have hSubmatrix :
      (thermalRealCovarianceMatrix hβ (fun i : I ↦ i.val)).submatrix
        (fun j : J ↦ ⟨j.val, hJI j.property⟩) (fun j : J ↦ ⟨j.val, hJI j.property⟩) =
          thermalRealCovarianceMatrix hβ (fun j : J ↦ j.val) := rfl
  simpa only [map_zero, thermalRealGaussian, hSubmatrix] using h

/-- The physical thermal Gaussian laws form a consistent family over finite sets of positions. -/
theorem isProjectiveMeasureFamily_thermalComplexGaussian {β : ℝ} (hβ : 0 < β) :
    IsProjectiveMeasureFamily (α := fun _ : Position ↦ ℂ)
      (fun S ↦ thermalComplexGaussian hβ (fun j : S ↦ j.val)) := by
  classical
  intro I J hJI
  let R := EuclideanSpace.restrict₂ (𝕜 := ℝ) hJI
  let F (p : EuclideanSpace ℝ I × EuclideanSpace ℝ I) (i : I) := Complex.mk (p.1 i) (p.2 i)
  let G (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) (j : J) := Complex.mk (p.1 j) (p.2 j)
  let μ := thermalRealGaussian hβ (fun i : I ↦ i.val)
  let ν := thermalRealGaussian hβ (fun j : J ↦ j.val)
  have hR := measurePreserving_restrict₂_thermalRealGaussian hβ hJI
  have hComm : Finset.restrict₂ (π := fun _ ↦ ℂ) hJI ∘ F = G ∘ Prod.map R R := by
    funext p j
    rfl
  have hF : Measurable F := measurable_gaussian_realPair
  have hG : Measurable G := measurable_gaussian_realPair
  have hRestrict : Measurable (Finset.restrict₂ (π := fun _ : Position ↦ ℂ) hJI) :=
    Finset.measurable_restrict₂ _
  change (ν.prod ν).map G = ((μ.prod μ).map F).map (Finset.restrict₂ (π := fun _ : Position ↦ ℂ) hJI)
  rw [Measure.map_map hRestrict hF, hComm,
    ← Measure.map_map hG (hR.measurable.prodMap hR.measurable),
    ← Measure.map_prod_map μ μ hR.measurable hR.measurable, hR.map_eq]

/-- The variance of the increment of one real component is the squared
distance between its two spectral vectors. -/
def thermalRealIncrementVariance {β : ℝ} (hβ : 0 < β) (x y : Position) : ℝ :=
  ‖thermalSpectralVector hβ x - thermalSpectralVector hβ y‖ ^ 2

theorem thermalRealIncrementVariance_nonneg {β : ℝ} (hβ : 0 < β) (x y : Position) :
    0 ≤ thermalRealIncrementVariance hβ x y := sq_nonneg _

private theorem thermalRealGaussian_map_sub_eval {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (i j : J) :
    (thermalRealGaussian hβ x).map (fun z ↦ z i - z j) =
      gaussianReal 0 (thermalRealIncrementVariance hβ (x i) (x j)).toNNReal := by
  let μ := thermalRealGaussian hβ x
  let A := thermalRealCovarianceMatrix hβ x
  have hGaussian (k : J) : HasGaussianLaw (fun z : EuclideanSpace ℝ J ↦ z k) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (EuclideanSpace.proj k)
  have hMean (k : J) : (∫ z, z k ∂μ) = 0 := by
    change (∫ z, (EuclideanSpace.proj k) z ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id,
      integral_id_thermalRealGaussian hβ x, map_zero]
  have hVar (k : J) : Var[fun z ↦ z k; μ] = A k k :=
    variance_eval_multivariateGaussian (thermalRealCovarianceMatrix_posSemidef hβ x) k
  have hCov : cov[fun z ↦ z i, fun z ↦ z j; μ] = A i j :=
    covariance_eval_multivariateGaussian (thermalRealCovarianceMatrix_posSemidef hβ x) i j
  have hSub : HasGaussianLaw (fun z : EuclideanSpace ℝ J ↦ z i - z j) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (EuclideanSpace.proj i - EuclideanSpace.proj j)
  change μ.map (fun z ↦ z i - z j) = _
  rw [hSub.map_eq_gaussianReal, integral_sub (hGaussian i).integrable (hGaussian j).integrable,
    hMean, hMean, sub_self, variance_fun_sub (hGaussian i).memLp_two (hGaussian j).memLp_two,
    hVar, hVar, hCov]
  congr 2
  simp only [A, thermalRealCovarianceMatrix, Matrix.gram_apply, thermalRealIncrementVariance,
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  rw [real_inner_comm (thermalSpectralVector hβ (x j)) (thermalSpectralVector hβ (x i))]
  ring

/-- The increment of the complex field is circular Gaussian with variance
twice that of its real component. -/
theorem thermalComplexGaussian_map_sub_eval {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (i j : J) :
    (thermalComplexGaussian hβ x).map (fun z ↦ z i - z j) =
      circularGaussian (2 * (thermalRealIncrementVariance hβ (x i) (x j)).toNNReal) := by
  let μ := thermalRealGaussian hβ x
  let F (p : EuclideanSpace ℝ J × EuclideanSpace ℝ J) (k : J) := Complex.mk (p.1 k) (p.2 k)
  let E (z : EuclideanSpace ℝ J) := z i - z j
  have hE : Measurable E := by unfold E; fun_prop
  have hD : Measurable (fun z : J → ℂ ↦ z i - z j) := (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hComp : (fun z : J → ℂ ↦ z i - z j) ∘ F = Complex.equivRealProdCLM.symm ∘ Prod.map E E := by
    funext p
    rfl
  change ((μ.prod μ).map F).map (fun z ↦ z i - z j) = _
  rw [Measure.map_map hD measurable_gaussian_realPair, hComp,
    ← Measure.map_map Complex.equivRealProdCLM.symm.continuous.measurable (hE.prodMap hE),
    ← Measure.map_prod_map μ μ hE hE, show μ.map E = _ from thermalRealGaussian_map_sub_eval hβ x i j,
    circularGaussian]
  simp

/-- The second spectral moment is finite. The Bose infrared denominator
cancels the squared momentum and the remaining majorant is Gaussian. -/
theorem integrable_thermalComponentSpectrum_momentum_sq {β : ℝ} (hβ : 0 < β) :
    Integrable (fun p ↦ momentumEuclideanNorm p ^ 2) (thermalComponentSpectrum β) := by
  let a := β * rescaledKineticCoefficient
  let D := 2 * (2 * Real.pi) ^ 3
  have ha : 0 < a := mul_pos hβ rescaledKineticCoefficient_pos
  have hD : 0 < D := by dsimp [D]; positivity
  let B := 2 / (a * D)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  unfold thermalComponentSpectrum
  rw [integrable_withDensity_iff ((measurable_thermalComponentDensity β).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (thermalComponentDensity_nonneg hβ.le _)]
  refine ((integrable_momentumGaussian (half_pos ha)).const_mul B).mono'
    (((continuous_momentumEuclideanNorm.pow 2).measurable.mul
      (measurable_thermalComponentDensity β)).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (thermalComponentDensity_nonneg hβ.le p))]
  by_cases hp : p = 0
  · subst p
    simp only [momentumEuclideanNorm_eq_norm_toLp, WithLp.toLp_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul]
    exact mul_nonneg hB (Real.exp_nonneg _)
  · have hp₀ : 0 < momentumEuclideanNorm p := by
      rw [momentumEuclideanNorm_eq_norm_toLp, norm_pos_iff]
      intro h
      have hZero : WithLp.toLp 2 (0 : Fin 3 → ℝ) = 0 := by simp
      exact hp ((WithLp.toLp_injective 2) (h.trans hZero.symm))
    have hGap : continuumIdealGap β 0 p = a * momentumEuclideanNorm p ^ 2 := by
      simp only [continuumIdealGap, add_zero, a, mul_assoc]
    unfold thermalComponentDensity
    rw [hGap]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (boseOccupation_le_two_exp_neg_half_div (mul_pos ha (sq_pos_of_pos hp₀))) hD.le)
      (sq_nonneg _)).trans_eq ?_
    rw [show -(a * momentumEuclideanNorm p ^ 2 / 2) = -(a / 2) * momentumEuclideanNorm p ^ 2 by ring]
    dsimp only [B]
    field_simp [ha.ne', hp₀.ne', hD.ne']

open private norm_exp_imaginary_sub_le from BoseEinstein.LocalStateWeylSpatialAverage

/-- The increment variance is bounded by squared spatial separation times
the physical second spectral moment. -/
theorem thermalRealIncrementVariance_le {β : ℝ} (hβ : 0 < β) (x y : Position) :
    thermalRealIncrementVariance hβ x y ≤ ‖x - y‖ ^ 2 *
      ∫ p, momentumEuclideanNorm p ^ 2 ∂thermalComponentSpectrum β := by
  let u := thermalSpectralVector hβ x
  let v := thermalSpectralVector hβ y
  change ‖u - v‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner (u - v) (u - v))
    ((integrable_thermalComponentSpectrum_momentum_sq hβ).const_mul _) ?_
  filter_upwards [Lp.coeFn_sub u v, (thermalSpectralPhase_memLp hβ x).coeFn_toLp,
    (thermalSpectralPhase_memLp hβ y).coeFn_toLp] with p hSub hx hy
  rw [real_inner_self_eq_norm_sq, hSub]
  change ‖u p - v p‖ ^ 2 ≤ _
  change u p = _ at hx
  change v p = _ at hy
  rw [hx, hy, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold thermalSpectralPhase
  simp only [mul_comm _ Complex.I]
  refine (norm_exp_imaginary_sub_le _ _).trans ?_
  rw [← inner_sub_left, momentumEuclideanNorm_eq_norm_toLp, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private theorem continuous_thermalSpectralVector {β : ℝ} (hβ : 0 < β) :
    Continuous (thermalSpectralVector hβ) := by
  let C := ∫ p, momentumEuclideanNorm p ^ 2 ∂thermalComponentSpectrum β
  have hC : 0 ≤ C := integral_nonneg (fun _ ↦ sq_nonneg _)
  let K : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  have hLip : LipschitzWith K (thermalSpectralVector hβ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).1
    rw [mul_pow, show (K : ℝ) ^ 2 = C from Real.sq_sqrt hC, mul_comm]
    exact thermalRealIncrementVariance_le hβ x y
  exact hLip.continuous

/-- Covariance entries depend continuously on the finite list of evaluation points. -/
theorem continuous_thermalRealCovarianceMatrix_apply {J : Type*} {β : ℝ} (hβ : 0 < β) (i j : J) :
    Continuous (fun x : J → Position ↦ thermalRealCovarianceMatrix hβ x i j) := by
  change Continuous (fun x : J → Position ↦
    ⟪thermalSpectralVector hβ (x i), thermalSpectralVector hβ (x j)⟫_ℝ)
  exact ((continuous_thermalSpectralVector hβ).comp (continuous_apply i)).inner
    ((continuous_thermalSpectralVector hβ).comp (continuous_apply j))

/-- The thermal law viewed as a probability measure with the weak topology. -/
def thermalComplexGaussianProbability {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) : ProbabilityMeasure (J → ℂ) :=
  ⟨thermalComplexGaussian hβ x, inferInstance⟩

/-- Convergence of each observation point implies weak convergence of
the joint thermal laws, including coincident limiting positions. -/
theorem tendsto_thermalComplexGaussian_of_tendsto {J : Type*} [Fintype J] [DecidableEq J]
    {β : ℝ} (hβ : 0 < β) {x : ℕ → J → Position} {y : J → Position} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ thermalComplexGaussianProbability hβ (x n)) atTop
      (𝓝 (thermalComplexGaussianProbability hβ y)) := by
  let R (a : J → Position) : ProbabilityMeasure (EuclideanSpace ℝ J) := ⟨thermalRealGaussian hβ a, inferInstance⟩
  have hReal : Tendsto (fun n ↦ R (x n)) atTop (𝓝 (R y)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    simp_rw [R, ProbabilityMeasure.coe_mk, thermalRealGaussian,
      charFun_multivariateGaussian (thermalRealCovarianceMatrix_posSemidef hβ _), inner_zero_right,
      Complex.ofReal_zero, zero_mul, zero_sub]
    have hQuad : Continuous (fun a : J → Position ↦
        dotProduct (fun i ↦ t i) (Matrix.mulVec (thermalRealCovarianceMatrix hβ a) (fun i ↦ t i))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_finsetSum _ (fun j _ ↦
        (continuous_thermalRealCovarianceMatrix_apply hβ i j).mul continuous_const)))
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hQuad).div_const 2).neg).continuousAt.tendsto.comp hx
  have hProd : Tendsto (fun n ↦ (R (x n)).prod (R (x n))) atTop (𝓝 ((R y).prod (R y))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hReal.prodMk_nhds hReal)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd continuous_gaussian_realPair

open private complex_add_coordinate_sq from BoseEinstein.CircularGaussianQuartic

/-- The squared norm is integrable and has the exact second moment for
each complex thermal increment. -/
theorem integral_thermalComplexGaussian_increment_sq {J : Type*} [Fintype J] [DecidableEq J]
    {β : ℝ} (hβ : 0 < β) (x : J → Position) (i j : J) :
    Integrable (fun z ↦ ‖z i - z j‖ ^ 2) (thermalComplexGaussian hβ x) ∧
      (∫ z, ‖z i - z j‖ ^ 2 ∂thermalComplexGaussian hβ x) = 2 * thermalRealIncrementVariance hβ (x i) (x j) := by
  let V := thermalRealIncrementVariance hβ (x i) (x j)
  let b : ℝ≥0 := 2 * V.toNNReal
  have hV : 0 ≤ V := thermalRealIncrementVariance_nonneg hβ (x i) (x j)
  have hb : (b : ℝ) = 2 * V := by
    simp only [b, NNReal.coe_mul, NNReal.coe_ofNat, Real.toNNReal_of_nonneg hV]
    rfl
  have hD : Measurable (fun z : J → ℂ ↦ z i - z j) := (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hW : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
  have hLaw := thermalComplexGaussian_map_sub_eval hβ x i j
  refine ⟨?_, ?_⟩
  · let μ := gaussianReal 0 (b / 2)
    have hCoord : Integrable (fun r : ℝ ↦ r ^ 2) μ := integrable_centeredGaussian_pow (b / 2) 2
    have hEq (z : ℝ × ℝ) : ‖Complex.equivRealProdCLM.symm z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      simpa using complex_add_coordinate_sq 0 z
    have hCirc : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (circularGaussian b) := by
      rw [circularGaussian, integrable_map_measure hW.aestronglyMeasurable
        Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable]
      change Integrable (fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm z‖ ^ 2) (μ.prod μ)
      rw [show (fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm z‖ ^ 2) =
        (fun z ↦ z.1 ^ 2) + (fun z ↦ z.2 ^ 2) from funext hEq]
      exact (hCoord.comp_fst μ).add (hCoord.comp_snd μ)
    exact (integrable_map_measure hW.aestronglyMeasurable hD.aemeasurable).1 (hLaw.symm ▸ hCirc)
  · rw [← integral_map hD.aemeasurable hW.aestronglyMeasurable, hLaw]
    change (∫ z, ‖z‖ ^ 2 ∂circularGaussian b) = 2 * V
    simpa [hb] using integral_circularGaussian_shift_sq b (0 : ℂ)

/-- The fourth complex moment of a thermal increment is eight times the
square of its real component variance. -/
theorem lintegral_thermalComplexGaussian_increment_fourth {J : Type*} [Fintype J] [DecidableEq J]
    {β : ℝ} (hβ : 0 < β) (x : J → Position) (i j : J) :
    (∫⁻ z, ENNReal.ofReal (‖z i - z j‖ ^ 4) ∂thermalComplexGaussian hβ x) =
      ENNReal.ofReal (8 * (thermalRealIncrementVariance hβ (x i) (x j)) ^ 2) := by
  let V := thermalRealIncrementVariance hβ (x i) (x j)
  let b : ℝ≥0 := 2 * V.toNNReal
  have hD : Measurable (fun z : J → ℂ ↦ z i - z j) := (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hW : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 4)) :=
    (continuous_norm.pow 4).measurable.ennreal_ofReal
  have hMom := circularGaussian_shift_fourth b 0
  have hInt : Integrable (fun z ↦ ‖z‖ ^ 4) (circularGaussian b) := by simpa using hMom.1
  have hVal : (∫ z, ‖z‖ ^ 4 ∂circularGaussian b) = 2 * (b : ℝ) ^ 2 := by simpa using hMom.2
  rw [← lintegral_map hW hD, thermalComplexGaussian_map_sub_eval]
  change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂circularGaussian b) = ENNReal.ofReal (8 * V ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ by positivity), hVal]
  have hV : 0 ≤ V := thermalRealIncrementVariance_nonneg hβ (x i) (x j)
  simp only [b, NNReal.coe_mul, NNReal.coe_ofNat, Real.toNNReal_of_nonneg hV]
  congr 1
  change 2 * (2 * V) ^ 2 = 8 * V ^ 2
  ring

/-- The constant in the fourth-moment Kolmogorov estimate. -/
def thermalGaussianContinuityConstant (β : ℝ) : ℝ≥0 :=
  ⟨8 * (∫ p, momentumEuclideanNorm p ^ 2 ∂thermalComponentSpectrum β) ^ 2, by positivity⟩

/-- Finite-dimensional thermal Gaussian increments obey the fourth-moment
bound with spatial exponent four, above the dimension three. -/
theorem lintegral_edist_thermalComplexGaussian_le {J : Type*} [Fintype J] [DecidableEq J] {β : ℝ}
    (hβ : 0 < β) (x : J → Position) (i j : J) :
    (∫⁻ z, edist (z i) (z j) ^ (4 : ℝ) ∂thermalComplexGaussian hβ x) ≤
      (thermalGaussianContinuityConstant β : ℝ≥0∞) * edist (x i) (x j) ^ (4 : ℝ) := by
  simp_rw [edist_dist, dist_eq_norm, show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_thermalComplexGaussian_increment_fourth, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (thermalGaussianContinuityConstant β).coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (thermalRealIncrementVariance_nonneg hβ (x i) (x j)) (thermalRealIncrementVariance_le hβ (x i) (x j)) 2)
    (by norm_num)).trans_eq ?_
  change _ = (8 * (∫ p, momentumEuclideanNorm p ^ 2 ∂thermalComponentSpectrum β) ^ 2) * ‖x i - x j‖ ^ 4
  ring

/-- Any realization of the thermal two-point laws has the Kolmogorov
moment bound with exponents `p = q = 4`. -/
theorem isKolmogorovProcess_of_thermalGaussian_pair_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {β : ℝ} (hβ : 0 < β) (ξ : Position → Ω → ℂ)
    (hMeas : ∀ x, Measurable (ξ x))
    (hPair : ∀ x y, P.map (fun ω (j : Bool) ↦ if j then ξ x ω else ξ y ω) =
      thermalComplexGaussian hβ (fun j : Bool ↦ if j then x else y)) :
    IsKolmogorovProcess ξ P 4 4 (thermalGaussianContinuityConstant β) := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hMeas (fun x y ↦ ?_) (by norm_num) (by norm_num)
  let G (z : Bool → ℂ) := edist (z true) (z false) ^ (4 : ℝ)
  let F (ω : Ω) (j : Bool) := if j then ξ x ω else ξ y ω
  have hF : Measurable F := .of_eval fun j ↦ by cases j <;> simp [F, hMeas]
  have hG : Measurable G := by
    unfold G
    fun_prop
  calc
    _ = ∫⁻ z, G z ∂P.map F := by
      rw [lintegral_map hG hF]
      rfl
    _ ≤ _ := by
      rw [show P.map F = _ from hPair x y]
      exact lintegral_edist_thermalComplexGaussian_le hβ (fun j : Bool ↦ if j then x else y) true false

/-- A fourth-moment bound and geometric mesh budgets control every edge
eventually almost surely. The edge count grows at rate `A`, the edge length
decays at rate `r`, and the increment threshold decays at rate `b`. -/
theorem ae_eventually_mesh_edge_increment_le_of_fourth {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x : ι → Position) (ξ : ι → Ω → ℂ) (E : ℕ → Finset (ι × ι))
    (hMeas : ∀ i, Measurable (ξ i)) {M N A L r b : ℝ≥0}
    (hb : b ≠ 0) (hRate : (A : ℝ≥0∞) * (r : ℝ≥0∞) ^ 4 / (b : ℝ≥0∞) ^ 4 < 1)
    (hMoment : ∀ i j, (∫⁻ ω, edist (ξ i ω) (ξ j ω) ^ (4 : ℕ) ∂P) ≤
      (M : ℝ≥0∞) * edist (x i) (x j) ^ (4 : ℕ))
    (hCount : ∀ n, ((E n).card : ℝ≥0∞) ≤ (N : ℝ≥0∞) * (A : ℝ≥0∞) ^ n)
    (hLength : ∀ n e, e ∈ E n → edist (x e.1) (x e.2) ≤ (L : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ E n, edist (ξ e.1 ω) (ξ e.2 ω) ≤ (b : ℝ≥0∞) ^ n := by
  let C : ℝ≥0 := N * M * L ^ 4
  let ρ : ℝ≥0∞ := (A : ℝ≥0∞) * (r : ℝ≥0∞) ^ 4 / (b : ℝ≥0∞) ^ 4
  let B (n : ℕ) (e : ι × ι) := {ω : Ω | (b : ℝ≥0∞) ^ n < edist (ξ e.1 ω) (ξ e.2 ω)}
  let S (n : ℕ) := ⋃ e ∈ E n, B n e
  have hb₀ : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hEdge (n : ℕ) (e : ι × ι) (he : e ∈ E n) : P (B n e) ≤
      (M : ℝ≥0∞) * ((L : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) ^ 4 / ((b : ℝ≥0∞) ^ n) ^ 4 := by
    let F (ω : Ω) := edist (ξ e.1 ω) (ξ e.2 ω) ^ (4 : ℕ)
    have hF : Measurable F := ((hMeas e.1).edist (hMeas e.2)).pow_const 4
    have hSub : B n e ⊆ {ω | ((b : ℝ≥0∞) ^ n) ^ (4 : ℕ) ≤ F ω} := by
      intro ω hω
      change (b : ℝ≥0∞) ^ n < edist (ξ e.1 ω) (ξ e.2 ω) at hω
      change ((b : ℝ≥0∞) ^ n) ^ 4 ≤ edist (ξ e.1 ω) (ξ e.2 ω) ^ 4
      exact pow_le_pow_left' hω.le 4
    refine (measure_mono hSub).trans ?_
    refine (meas_ge_le_lintegral_div hF.aemeasurable (pow_ne_zero _ (pow_ne_zero _ hb₀))
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))).trans ?_
    exact ENNReal.div_le_div_right ((hMoment e.1 e.2).trans (by gcongr; exact hLength n e he)) _
  have hSet (n : ℕ) : P (S n) ≤ (C : ℝ≥0∞) * ρ ^ n := by
    let D : ℝ≥0∞ := (M : ℝ≥0∞) * ((L : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) ^ 4 / ((b : ℝ≥0∞) ^ n) ^ 4
    calc
      _ ≤ ∑ e ∈ E n, P (B n e) := measure_biUnion_finset_le (E n) (B n)
      _ ≤ ∑ _e ∈ E n, D := Finset.sum_le_sum (fun e he ↦ hEdge n e he)
      _ = ((E n).card : ℝ≥0∞) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ≥0∞) * (A : ℝ≥0∞) ^ n) * D := by gcongr; exact hCount n
      _ = _ := by
        have hPow (a : ℝ≥0∞) : (a ^ n) ^ 4 = (a ^ 4) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
        simp only [C, ρ, D, ENNReal.coe_mul, ENNReal.coe_pow, div_eq_mul_inv, mul_pow,
          hPow, ENNReal.inv_pow]
        ring
  have hSum : (∑' n, P (S n)) ≠ ∞ := by
    have hGeom : (∑' n : ℕ, ρ ^ n) < ∞ := tsum_geometric_lt_top.2 hRate
    refine ne_of_lt ((ENNReal.tsum_le_tsum hSet).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact (ENNReal.mul_ne_top ENNReal.coe_ne_top hGeom.ne).lt_top
  exact (ae_eventually_notMem hSum).mono fun ω hω ↦ hω.mono fun n hn e he ↦
    le_of_not_gt fun h ↦ hn (mem_iUnion₂.mpr ⟨e, he, h⟩)

/-- On three-dimensional dyadic meshes the increment threshold `(9/10)^n`
is eventually valid for all edges almost surely. -/
theorem ae_eventually_dyadic_edge_increment_le_of_fourth {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x : ι → Position) (ξ : ι → Ω → ℂ) (E : ℕ → Finset (ι × ι))
    (hMeas : ∀ i, Measurable (ξ i)) {M N L : ℝ≥0}
    (hMoment : ∀ i j, (∫⁻ ω, edist (ξ i ω) (ξ j ω) ^ (4 : ℕ) ∂P) ≤
      (M : ℝ≥0∞) * edist (x i) (x j) ^ (4 : ℕ))
    (hCount : ∀ n, ((E n).card : ℝ≥0∞) ≤ (N : ℝ≥0∞) * 8 ^ n)
    (hLength : ∀ n e, e ∈ E n → edist (x e.1) (x e.2) ≤ (L : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ E n, edist (ξ e.1 ω) (ξ e.2 ω) ≤ (9 / 10 : ℝ≥0∞) ^ n := by
  have hRateN : (8 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 / (9 / 10) ^ 4 < 1 := by
    exact_mod_cast (show (8 : ℝ) * (2 : ℝ)⁻¹ ^ 4 / (9 / 10) ^ 4 < 1 by norm_num)
  have hRate : ((8 : ℝ≥0) : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 4 /
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ 4 < 1 := by
    have hCast := ENNReal.coe_lt_coe.mpr hRateN
    simpa only [ENNReal.coe_div (by norm_num : ((9 / 10 : ℝ≥0) ^ 4) ≠ 0), ENNReal.coe_mul,
      ENNReal.coe_pow, ENNReal.coe_one] using hCast
  have h := ae_eventually_mesh_edge_increment_le_of_fourth P x ξ E hMeas
    (M := M) (N := N) (L := L) (A := 8) (r := 2⁻¹) (b := 9 / 10) (by norm_num) hRate hMoment
    (fun n ↦ by simpa only [ENNReal.coe_ofNat] using hCount n)
    (fun n e he ↦ by simpa only [ENNReal.coe_inv_two] using hLength n e he)
  simpa only [ENNReal.coe_div (by norm_num : (10 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h

end
end BoseEinstein

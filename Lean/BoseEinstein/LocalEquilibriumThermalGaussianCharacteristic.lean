import BoseEinstein.LocalEquilibriumThermalGaussianFamily
import BoseEinstein.CanonicalSelectedHusimiTranslation

/-! # Spectral characteristic of finite thermal Gaussian probes -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

open private thermalSpectralPhase thermalSpectralPhase_memLp thermalSpectralVector
  measurable_thermalComponentDensity thermalComponentDensity_nonneg measurable_gaussian_realPair
  from BoseEinstein.LocalEquilibriumThermalGaussianFamily

noncomputable section

local instance : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ

variable {J : Type*} [Fintype J]

/-- The two real component spectra give the physical continuum Bose
covariance with the manuscript's momentum normalization. -/
theorem two_mul_integral_thermalComponentSpectrum_eq_continuumThermalWeylCovariance
    {β : ℝ} (hβ : 0 ≤ β) (q : (Fin 3 → ℝ) → ℝ) :
    2 * (∫ p, q p ∂thermalComponentSpectrum β) = continuumThermalWeylCovariance β q := by
  rw [thermalComponentSpectrum, integral_withDensity_eq_integral_toReal_smul
    ((measurable_thermalComponentDensity β).ennreal_ofReal)
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (thermalComponentDensity_nonneg hβ _), smul_eq_mul]
  unfold thermalComponentDensity continuumThermalWeylCovariance
  rw [← integral_const_mul, ← integral_div]
  congr 1
  funext p
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private def thermalProbeSpectralSum (x : J → Position) (a : J → ℂ) (p : Fin 3 → ℝ) : ℂ :=
  ∑ j, a j * thermalSpectralPhase (x j) p

private theorem thermalProbeSpectralSum_memLp {β : ℝ} (hβ : 0 < β)
    (x : J → Position) (a : J → ℂ) :
    MemLp (thermalProbeSpectralSum x a) 2 (thermalComponentSpectrum β) := by
  have h := memLp_finsetSum' Finset.univ (fun j _ ↦ (thermalSpectralPhase_memLp hβ (x j)).const_smul (a j))
  have hSum : (∑ j, a j • thermalSpectralPhase (x j)) = thermalProbeSpectralSum x a := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, thermalProbeSpectralSum]
  rwa [hSum] at h

private theorem integrable_thermalProbeSpectralSum_norm_sq {β : ℝ} (hβ : 0 < β)
    (x : J → Position) (a : J → ℂ) :
    Integrable (fun p ↦ ‖thermalProbeSpectralSum x a p‖ ^ 2) (thermalComponentSpectrum β) :=
  (memLp_two_iff_integrable_sq_norm (thermalProbeSpectralSum_memLp hβ x a).aestronglyMeasurable).1
    (thermalProbeSpectralSum_memLp hβ x a)

private theorem spectralNormSq_eq_gram {β : ℝ} (hβ : 0 < β) (x : J → Position) (a : J → ℝ) :
    a ⬝ᵥ (thermalRealCovarianceMatrix hβ x *ᵥ a) =
      ∫ p, ‖thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p‖ ^ 2 ∂thermalComponentSpectrum β := by
  let V (j : J) := thermalSpectralVector hβ (x j)
  let S := ∑ j, a j • V j
  have hSum : S =ᵐ[thermalComponentSpectrum β] thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ a j • V j),
      ae_all_iff.2 (fun j ↦ Lp.coeFn_smul (a j) (V j)),
      ae_all_iff.2 (fun j ↦ (thermalSpectralPhase_memLp hβ (x j)).coeFn_toLp)] with p hs hc hp
    rw [hs]
    simp only [thermalProbeSpectralSum, Finset.sum_apply, hc, Pi.smul_apply, Complex.real_smul]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg ((a j : ℂ) * ·) (hp j))
  have hGram : (a ⬝ᵥ (thermalRealCovarianceMatrix hβ x *ᵥ a)) = ⟪S, S⟫_ℝ := by
    simpa only [thermalRealCovarianceMatrix, star_trivial, V, S] using
      Matrix.star_dotProduct_gram_mulVec (fun j ↦ thermalSpectralVector hβ (x j)) a a
  rw [hGram, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hSum] with p hp
  rw [real_inner_self_eq_norm_sq, hp]

private theorem thermalRealGaussian_char {β : ℝ} (hβ : 0 < β) [DecidableEq J]
    (x : J → Position) (a : J → ℝ) :
    (∫ z : EuclideanSpace ℝ J, Complex.exp ((↑(∑ j, a j * z j) : ℂ) * Complex.I) ∂thermalRealGaussian hβ x) =
      Complex.exp ((- (∫ p, ‖thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p‖ ^ 2
        ∂thermalComponentSpectrum β) / 2 : ℝ) : ℂ) := by
  let v : EuclideanSpace ℝ J := WithLp.toLp 2 a
  have hInner (z : EuclideanSpace ℝ J) : ⟪z, v⟫_ℝ = ∑ j, a j * z j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun j _ ↦ by
      rw [RCLike.inner_apply']
      exact mul_comm (z j) (a j))
  change (∫ z : EuclideanSpace ℝ J, Complex.exp ((↑(∑ j, a j * z j) : ℂ) * Complex.I)
    ∂thermalRealGaussian hβ x) = _
  simp_rw [← hInner, ← charFun_apply, thermalRealGaussian,
    charFun_multivariateGaussian (thermalRealCovarianceMatrix_posSemidef hβ x),
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  change Complex.exp (-(↑(a ⬝ᵥ (thermalRealCovarianceMatrix hβ x *ᵥ a)) / 2)) = _
  rw [spectralNormSq_eq_gram]
  congr 1
  push_cast
  ring

private theorem thermalRealGaussian_char_twice {β : ℝ} (hβ : 0 < β) [DecidableEq J]
    (x : J → Position) (a : J → ℝ) :
    (∫ z : EuclideanSpace ℝ J, Complex.exp ((↑(2 * ∑ j, a j * z j) : ℂ) * Complex.I) ∂thermalRealGaussian hβ x) =
      Complex.exp ((-2 * ∫ p, ‖thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p‖ ^ 2
        ∂thermalComponentSpectrum β : ℝ) : ℂ) := by
  have hScale (p : Fin 3 → ℝ) :
      thermalProbeSpectralSum x (fun j ↦ ((2 * a j : ℝ) : ℂ)) p =
        2 * thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p := by
    simp only [thermalProbeSpectralSum, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.mul_sum, mul_assoc]
  have hNorm (p : Fin 3 → ℝ) :
      ‖thermalProbeSpectralSum x (fun j ↦ ((2 * a j : ℝ) : ℂ)) p‖ ^ 2 =
        4 * ‖thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p‖ ^ 2 := by rw [hScale, norm_mul, mul_pow]; norm_num
  have hChar := thermalRealGaussian_char hβ x (fun j ↦ 2 * a j)
  simp only [mul_assoc, ← Finset.mul_sum, hNorm, integral_const_mul] at hChar
  rw [hChar]
  congr 1
  push_cast
  ring

private theorem thermalSpectrum_map_neg (β : ℝ) :
    (thermalComponentSpectrum β).map (fun p ↦ -p) = thermalComponentSpectrum β := by
  unfold thermalComponentSpectrum
  apply map_withDensity_of_invariant (Measure.measurePreserving_neg (volume : Measure (Fin 3 → ℝ)))
    (measurable_thermalComponentDensity β).ennreal_ofReal
  intro p
  simp only [thermalComponentDensity, continuumIdealGap,
    momentumEuclideanNorm_eq_norm_toLp, WithLp.toLp_neg, norm_neg]

private theorem thermalProbeSpectralSum_neg_real (x : J → Position) (a : J → ℝ) (p : Fin 3 → ℝ) :
    thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) (-p) =
      conj (thermalProbeSpectralSum x (fun j ↦ (a j : ℂ)) p) := by
  have h (y : Position) : thermalSpectralPhase y (-p) = conj (thermalSpectralPhase y p) := by
    simp only [thermalSpectralPhase, WithLp.toLp_neg, inner_neg_right, Complex.ofReal_neg, neg_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  simp only [thermalProbeSpectralSum, map_sum, map_mul, Complex.conj_ofReal, h]

private theorem thermalProbeSpectralSum_re_im (x : J → Position) (a : J → ℂ) (p : Fin 3 → ℝ) :
    thermalProbeSpectralSum x a p = thermalProbeSpectralSum x (fun j ↦ ((a j).re : ℂ)) p +
      Complex.I * thermalProbeSpectralSum x (fun j ↦ ((a j).im : ℂ)) p := by
  simp only [thermalProbeSpectralSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I]
  rw [Complex.re_add_im]

private theorem thermalProbeSpectralEnergy_neg (β : ℝ) (x : J → Position) (a : J → ℂ) :
    (∫ p, ‖thermalProbeSpectralSum x a (-p)‖ ^ 2 ∂thermalComponentSpectrum β) =
      ∫ p, ‖thermalProbeSpectralSum x a p‖ ^ 2 ∂thermalComponentSpectrum β := by
  have hC : Continuous (fun p ↦ ‖thermalProbeSpectralSum x a p‖ ^ 2) := by
    unfold thermalProbeSpectralSum thermalSpectralPhase
    fun_prop
  rw [← integral_map measurable_neg.aemeasurable hC.aestronglyMeasurable, thermalSpectrum_map_neg]

set_option maxHeartbeats 800000 in
private theorem thermalProbeSpectralEnergy_re_im {β : ℝ} (hβ : 0 < β)
    (x : J → Position) (a : J → ℂ) :
    (∫ p, ‖thermalProbeSpectralSum x a p‖ ^ 2 ∂thermalComponentSpectrum β) =
      (∫ p, ‖thermalProbeSpectralSum x (fun j ↦ ((a j).re : ℂ)) p‖ ^ 2 ∂thermalComponentSpectrum β) +
      (∫ p, ‖thermalProbeSpectralSum x (fun j ↦ ((a j).im : ℂ)) p‖ ^ 2 ∂thermalComponentSpectrum β) := by
  let R (p : Fin 3 → ℝ) := thermalProbeSpectralSum x (fun j ↦ ((a j).re : ℂ)) p
  let I (p : Fin 3 → ℝ) := thermalProbeSpectralSum x (fun j ↦ ((a j).im : ℂ)) p
  let G (p : Fin 3 → ℝ) := ‖thermalProbeSpectralSum x a p‖ ^ 2
  let K (p : Fin 3 → ℝ) := ‖R p‖ ^ 2 + ‖I p‖ ^ 2
  let μ := thermalComponentSpectrum β
  have hG : Integrable G μ := integrable_thermalProbeSpectralSum_norm_sq hβ x a
  have hPres : MeasurePreserving (fun p : Fin 3 → ℝ ↦ -p) μ μ :=
    ⟨measurable_neg, thermalSpectrum_map_neg β⟩
  have hGn : Integrable (fun p ↦ G (-p)) μ := hPres.integrable_comp_of_integrable hG
  have hIntR : Integrable (fun p ↦ ‖R p‖ ^ 2) μ := integrable_thermalProbeSpectralSum_norm_sq hβ x _
  have hIntI : Integrable (fun p ↦ ‖I p‖ ^ 2) μ := integrable_thermalProbeSpectralSum_norm_sq hβ x _
  have hPt (p : Fin 3 → ℝ) : G p + G (-p) = 2 * K p := by
    have hNorm : ‖thermalProbeSpectralSum x a (-p)‖ = ‖R p - Complex.I * I p‖ := by
      rw [thermalProbeSpectralSum_re_im, thermalProbeSpectralSum_neg_real, thermalProbeSpectralSum_neg_real]
      change ‖conj (R p) + Complex.I * conj (I p)‖ = _
      rw [← Complex.norm_conj (R p - Complex.I * I p), map_sub, map_mul (starRingEnd ℂ),
        Complex.conj_I, neg_mul, sub_neg_eq_add]
    change ‖thermalProbeSpectralSum x a p‖ ^ 2 + ‖thermalProbeSpectralSum x a (-p)‖ ^ 2 = 2 * K p
    rw [thermalProbeSpectralSum_re_im x a p, hNorm]
    simpa only [R, I, K, norm_mul, Complex.norm_I, one_mul] using
      parallelogram_law_with_norm ℂ (R p) (Complex.I * I p)
  have h := integral_congr_ae (μ := μ) (Eventually.of_forall hPt)
  rw [integral_add hG hGn, show (∫ p, G (-p) ∂μ) = ∫ p, G p ∂μ from thermalProbeSpectralEnergy_neg β x a,
    integral_const_mul, show (∫ p, K p ∂μ) = (∫ p, ‖R p‖ ^ 2 ∂μ) + ∫ p, ‖I p‖ ^ 2 ∂μ
      from integral_add hIntR hIntI] at h
  change (∫ p, G p ∂μ) = (∫ p, ‖R p‖ ^ 2 ∂μ) + ∫ p, ‖I p‖ ^ 2 ∂μ
  linarith

/-- The finite thermal Gaussian characteristic has the exact spectral
covariance of its complex linear probe. -/
theorem integral_thermalComplexGaussian_weyl {β : ℝ} (hβ : 0 < β) [DecidableEq J]
    (x : J → Position) (a : J → ℂ) :
    (∫ z, Complex.exp (∑ j, (conj (z j) * a j - conj (a j) * z j)) ∂thermalComplexGaussian hβ x) =
      Complex.exp ((-2 * ∫ p, ‖∑ j, a j *
        Complex.exp ((↑(-⟪x j, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I)‖ ^ 2
        ∂thermalComponentSpectrum β : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ J
  let μ := thermalRealGaussian hβ x
  let F (p : E × E) (j : J) := Complex.mk (p.1 j) (p.2 j)
  let A (z : J → ℂ) := Complex.exp (∑ j, (conj (z j) * a j - conj (a j) * z j))
  have hA : Continuous A := by unfold A; fun_prop
  have hF : Measurable F := measurable_gaussian_realPair
  have hExp (p : E × E) : A (F p) =
      Complex.exp ((↑(2 * ∑ j, (a j).im * p.1 j) : ℂ) * Complex.I) *
        Complex.exp ((↑(2 * ∑ j, -(a j).re * p.2 j) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    unfold A
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Complex.ext <;>
      simp [F, Complex.mul_re, Complex.mul_im] <;> ring
  have hNeg (p : Fin 3 → ℝ) :
      thermalProbeSpectralSum x (fun j ↦ ((-(a j).re : ℝ) : ℂ)) p =
        -thermalProbeSpectralSum x (fun j ↦ ((a j).re : ℂ)) p := by
    simp only [thermalProbeSpectralSum, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  have hPhase (p : Fin 3 → ℝ) : (∑ j, a j *
      Complex.exp ((↑(-⟪x j, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I)) =
      thermalProbeSpectralSum x a (-p) := by
    simp only [thermalProbeSpectralSum, thermalSpectralPhase, WithLp.toLp_neg, inner_neg_right]
  change (∫ z, A z ∂(μ.prod μ).map F) = _
  rw [integral_map hF.aemeasurable hA.aestronglyMeasurable]
  simp_rw [hExp]
  rw [integral_prod_mul
      (fun z : E ↦ Complex.exp ((↑(2 * ∑ j, (a j).im * z j) : ℂ) * Complex.I))
      (fun z : E ↦ Complex.exp ((↑(2 * ∑ j, -(a j).re * z j) : ℂ) * Complex.I)),
    thermalRealGaussian_char_twice hβ x, thermalRealGaussian_char_twice hβ x]
  simp_rw [hNeg, norm_neg, hPhase]
  rw [← Complex.exp_add, thermalProbeSpectralEnergy_neg β x a, thermalProbeSpectralEnergy_re_im hβ x a]
  congr 1
  push_cast
  ring

end
end BoseEinstein

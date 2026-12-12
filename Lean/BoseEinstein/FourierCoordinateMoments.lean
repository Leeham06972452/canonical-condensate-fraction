import BoseEinstein.FourierCoordinateDerivatives
import BoseEinstein.CartesianMultilinearNorm
import BoseEinstein.TorusPositionDerivatives
import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

/-!
# The low derivative moments of a finite physical Fourier wave
-/

namespace BoseEinstein

open Filter Function MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate

noncomputable section

/-- A finite superposition in the normalized labelled Fourier basis. -/
def configurationFourierPolynomial (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (X : Configuration b) : ℂ :=
  ∑ k ∈ S, c k * configurationWave b k X

theorem continuous_configurationFourierPolynomial (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) :
    Continuous (configurationFourierPolynomial b S c) :=
  continuous_finsetSum _ (fun k _ ↦ continuous_const.mul (configurationWave b k).continuous)

theorem contDiff_configurationFourierPolynomial_lift (b : Box)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    ContDiff ℝ ∞ (fun Z : LiftedConfiguration b ↦ configurationFourierPolynomial b S c (projectConfiguration b Z)) :=
  ContDiff.sum (fun k _ ↦ (contDiff_configurationWave_lift b k).const_smul (c k))

private def configurationModeDerivativeTensor (b : Box) (i : Fin b.particles) (m : ℕ)
    (k : ModeAssignment b.particles) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin 3 → ℝ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compContinuousLinearMap
    (fun _ ↦ localFourierCoordinatePhase b k i)

private theorem iteratedFDeriv_configurationFourierPolynomial_slice_tensor (b : Box) (i : Fin b.particles)
    (m : ℕ) (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ)
    (Z : LiftedConfiguration b) (x : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ configurationFourierPolynomial b S c (projectConfiguration b (update Z i y))) x =
      ∑ k ∈ S, (c k * configurationWave b k (projectConfiguration b (update Z i x))) •
        configurationModeDerivativeTensor b i m k := by
  let term (k : ModeAssignment b.particles) (x : Fin 3 → ℝ) :=
    c k • configurationWave b k (projectConfiguration b (update Z i x))
  change iteratedFDeriv ℝ m (fun y ↦ ∑ k ∈ S, term k y) x = _
  have hTerm (k : ModeAssignment b.particles) : ContDiff ℝ ∞ (term k) :=
    (contDiff_configurationWave_slice b k Z i).const_smul (c k)
  rw [iteratedFDeriv_fun_sum_apply (fun k _ ↦ ((hTerm k).of_le (by simp)).contDiffAt)]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  ext v
  dsimp only [term]
  rw [iteratedFDeriv_const_smul_apply' (((contDiff_configurationWave_slice b k Z i).of_le (by simp)).contDiffAt),
    smul_apply, iteratedFDeriv_configurationWave_slice]
  simp only [configurationModeDerivativeTensor, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
  ring

private theorem configurationPositionIteratedDerivative_polynomial (b : Box) (i : Fin b.particles)
    (m : ℕ) (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ)
    (X : Configuration b) :
    configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c) X =
      ∑ k ∈ S, (c k * configurationWave b k X) • configurationModeDerivativeTensor b i m k := by
  unfold configurationPositionIteratedDerivative
  rw [iteratedFDeriv_configurationFourierPolynomial_slice_tensor, update_eq_self, project_liftConfiguration]

/-- One-position derivatives of a physical Fourier polynomial do not depend
on which Cartesian representative is used to compute the derivative. -/
theorem iteratedFDeriv_configurationFourierPolynomial_slice (b : Box) (i : Fin b.particles)
    (m : ℕ) (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ)
    (Z : LiftedConfiguration b) (x : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ configurationFourierPolynomial b S c (projectConfiguration b (update Z i y))) x =
      configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c)
        (projectConfiguration b (update Z i x)) := by
  rw [iteratedFDeriv_configurationFourierPolynomial_slice_tensor, configurationPositionIteratedDerivative_polynomial]

theorem continuous_configurationPositionIteratedDerivative_polynomial (b : Box) (i : Fin b.particles) (m : ℕ)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    Continuous (configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c)) := by
  have hEq : configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c) =
      (fun X ↦ ∑ k ∈ S, (c k * configurationWave b k X) • configurationModeDerivativeTensor b i m k) :=
    funext (configurationPositionIteratedDerivative_polynomial b i m S c)
  rw [hEq]
  exact continuous_finsetSum _ (fun k _ ↦
    (continuous_const.mul (configurationWave b k).continuous).smul continuous_const)

theorem configurationPositionIteratedDerivative_polynomial_coordinates (b : Box) (i : Fin b.particles)
    (m : ℕ) (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ)
    (j : Fin m → Fin 3) (X : Configuration b) :
    configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c) X
      (fun t ↦ Pi.single (j t) (1 : ℝ)) =
        configurationFourierPolynomial b S (fun k ↦ c k * ∏ t, kineticFactor b k (i, j t)) X := by
  rw [configurationPositionIteratedDerivative_polynomial]
  simp only [configurationFourierPolynomial, sum_apply, smul_apply, configurationModeDerivativeTensor,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    localFourierCoordinatePhase_single, smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

theorem configurationFourierPolynomial_sum_ae (b : Box)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    (fun X ↦ (∑ k ∈ S, c k • configurationFourierBasis b k : ConfigurationL2 b) X) =ᵐ[volume]
      configurationFourierPolynomial b S c := by
  have hTerm (k : ModeAssignment b.particles) :
      (fun X ↦ (c k • configurationFourierBasis b k : ConfigurationL2 b) X) =ᵐ[volume]
        fun X ↦ c k * configurationWave b k X := by
    filter_upwards [Lp.coeFn_smul (c k) (configurationFourierBasis b k),
      configurationFourierBasis_ae_eq b k] with X hx hy
    rw [hx]
    change c k * (configurationFourierBasis b k) X = _
    rw [hy]
  refine (Lp.coeFn_finsetSum S (fun k ↦ c k • configurationFourierBasis b k)).trans ?_
  have hSum := eventuallyEq_sum (s := S) (fun k _ ↦ hTerm k)
  filter_upwards [hSum] with X hX
  simpa only [configurationFourierPolynomial, Finset.sum_apply] using hX

/-- Parseval's identity for a finite normalized physical Fourier wave. -/
theorem integral_norm_sq_configurationFourierPolynomial (b : Box)
    (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ) :
    (∫ X, ‖configurationFourierPolynomial b S c X‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let v : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
  have hv : (v : Configuration b → ℂ) =ᵐ[volume] configurationFourierPolynomial b S c :=
    configurationFourierPolynomial_sum_ae b S c
  calc
    _ = ∫ X, ‖v X‖ ^ 2 := integral_congr_ae (hv.symm.mono (fun X h ↦ by rw [h]))
    _ = ‖v‖ ^ 2 := (OAI.IndicatorStrong.norm_sq_integral v).symm
    _ = _ := by
      rw [@norm_sq_eq_re_inner ℂ]
      change (⟪∑ k ∈ S, c k • configurationFourierBasis b k,
        ∑ k ∈ S, c k • configurationFourierBasis b k⟫_ℂ).re = _
      rw [(configurationFourierBasis b).orthonormal.inner_sum c c S]
      simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem sum_cartesian_momentum_multipliers (b : Box) (k : ModeAssignment b.particles)
    (i : Fin b.particles) (m : ℕ) :
    (∑ j : Fin m → Fin 3, ‖∏ t, kineticFactor b k (i, j t)‖ ^ 2) =
      momentumNorm b.side (k i) ^ (2 * m) := by
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin 3) ↦ ‖kineticFactor b k (i, j)‖ ^ 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  congr 1
  rw [momentumNorm_sq_eq_sum]
  simp only [kineticFactor, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs]
  simp_rw [← abs_mul, sq_abs]

set_option maxHeartbeats 1350000 in
/-- The integrated squared one-position derivative of a finite physical
Fourier wave is bounded by its spectral momentum moment of order twice the
derivative order. -/
theorem integral_configurationPositionIteratedDerivative_polynomial_le
    (b : Box) (i : Fin b.particles) (m : ℕ) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) :
    (∫ X, ‖configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c) X‖ ^ 2) ≤
      (3 : ℝ) ^ m * ∑ k ∈ S, ‖c k‖ ^ 2 * momentumNorm b.side (k i) ^ (2 * m) := by
  let V (X : Configuration b) :=
    configurationPositionIteratedDerivative b i m (configurationFourierPolynomial b S c) X
  let g (j : Fin m → Fin 3) := configurationFourierPolynomial b S
    (fun k ↦ c k * ∏ t, kineticFactor b k (i, j t))
  have hV : Continuous V := continuous_configurationPositionIteratedDerivative_polynomial b i m S c
  have hg (j : Fin m → Fin 3) : Continuous (g j) := continuous_configurationFourierPolynomial b S _
  have hInt {f : Configuration b → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
  have hG (j : Fin m → Fin 3) : Integrable (fun X ↦ ‖g j X‖ ^ 2) := hInt ((hg j).norm.pow 2)
  have hI := integrable_finsetSum Finset.univ (fun j _ ↦ hG j)
  have h := integral_mono_ae (hInt (hV.norm.pow 2)) (hI.const_mul ((3 : ℝ) ^ m)) (by
    apply Eventually.of_forall
    intro X
    have h := norm_multilinear_sq_le_cartesian_sum (V X)
    simp_rw [V, configurationPositionIteratedDerivative_polynomial_coordinates] at h
    exact h)
  change (∫ X, ‖V X‖ ^ 2) ≤ ∫ X, (3 : ℝ) ^ m * ∑ j, ‖g j X‖ ^ 2 at h
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ ↦ hG j)] at h
  refine h.trans_eq ?_
  congr 1
  simp only [g, integral_norm_sq_configurationFourierPolynomial, norm_mul, mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_cartesian_momentum_multipliers]

end
end BoseEinstein

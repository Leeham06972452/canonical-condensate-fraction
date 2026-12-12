import BoseEinstein.Fourier
import BoseEinstein.LocalStateTranslationMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spatially averaged Weyl measurement tests

The spatial average makes the high-mode Lipschitz constant depend on the
largest Fourier coefficient, through Parseval on the periodic box.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal

noncomputable section

/-- Probability Haar measure on the rescaled spatial torus. -/
def weylSpatialHaar : Measure (UnitAddTorus (Fin 3)) :=
  Measure.pi fun _ ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)

instance : IsProbabilityMeasure weylSpatialHaar := by
  unfold weylSpatialHaar
  infer_instance

private theorem integral_weyl_fourier_polynomial_norm_sq {J : Type*} [Fintype J]
    (k : J → Mode) (hk : Function.Injective k) (c : J → ℂ) :
    (∫ x, ‖∑ j, c j * UnitAddTorus.mFourier (k j) x‖ ^ 2 ∂weylSpatialHaar) = ∑ j, ‖c j‖ ^ 2 := by
  let u (j : J) : Lp ℂ 2 weylSpatialHaar := UnitAddTorus.mFourierLp 2 (k j)
  let S : Lp ℂ 2 weylSpatialHaar := ∑ j, c j • u j
  have hAE : (fun x ↦ S x) =ᵐ[weylSpatialHaar] fun x ↦ ∑ j, c j * UnitAddTorus.mFourier (k j) x := by
    have hSum := Lp.coeFn_finsetSum (μ := weylSpatialHaar) Finset.univ (fun j ↦ c j • u j)
    filter_upwards [hSum, ae_all_iff.2 (fun j ↦ Lp.coeFn_smul (c j) (u j)),
      ae_all_iff.2 (fun j ↦ UnitAddTorus.coeFn_mFourierLp 2 (k j))] with x hx hs hu
    rw [hx]
    simp only [Finset.sum_apply, hs, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg (c j * ·) (hu j))
  have H : Orthonormal ℂ u := UnitAddTorus.orthonormal_mFourier.comp k hk
  calc
    _ = ∫ x, ‖S x‖ ^ 2 ∂weylSpatialHaar :=
      integral_congr_ae (hAE.symm.mono fun _ hx ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hx)
    _ = ‖S‖ ^ 2 := integral_lp_norm_sq S
    _ = _ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change (⟪∑ j, c j • u j, ∑ j, c j • u j⟫_ℂ).re = _
      rw [H.inner_sum c c Finset.univ, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem integral_norm_le_sqrt_integral_norm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (p := (2 : ℝ)) (q := 2) (μ := μ)
    Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp (fun _ : X ↦ (1 : ℂ)) (ENNReal.ofReal 2) μ from memLp_const 1)
  simpa only [norm_one, mul_one, Real.rpow_two, one_pow, Real.one_rpow, integral_const, probReal_univ,
    one_smul, Real.sqrt_eq_rpow] using h

private theorem norm_exp_imaginary_sub_le (s t : ℝ) :
    ‖Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t)‖ ≤ |s - t| := by
  have h : Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t) =
      Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The finite-mode phase at a position of the rescaled torus. The weights
carry the factor `V⁻¹/²` and the physical Fourier amplitudes. -/
def weylSpatialTest (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ)
    (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) (x : UnitAddTorus (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (2 * ((∑ i, conj (z.1 i) * a i * UnitAddTorus.mFourier (-lo i) x) +
    (∑ j, conj (z.2 j) * b j * UnitAddTorus.mFourier (-hi j) x)).im : ℝ))

theorem norm_weylSpatialTest (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ)
    (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) (x : UnitAddTorus (Fin 3)) :
    ‖weylSpatialTest lo hi a b z x‖ = 1 := by
  rw [weylSpatialTest, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_weylSpatialTest (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ) :
    Continuous (Function.uncurry (weylSpatialTest lo hi a b)) := by
  have hX (k : Mode) : Continuous (fun x : (EuclideanSpace ℂ I × EuclideanSpace ℂ J) ×
      UnitAddTorus (Fin 3) ↦ UnitAddTorus.mFourier k x.2) :=
    (UnitAddTorus.mFourier k).continuous.comp continuous_snd
  have hA (i : I) : Continuous (fun x : (EuclideanSpace ℂ I × EuclideanSpace ℂ J) ×
      UnitAddTorus (Fin 3) ↦ x.1.1 i) := (PiLp.continuous_apply 2 (fun _ : I ↦ ℂ) i).comp
    (continuous_fst.comp continuous_fst)
  have hB (j : J) : Continuous (fun x : (EuclideanSpace ℂ I × EuclideanSpace ℂ J) ×
      UnitAddTorus (Fin 3) ↦ x.1.2 j) := (PiLp.continuous_apply 2 (fun _ : J ↦ ℂ) j).comp
    (continuous_snd.comp continuous_fst)
  unfold Function.uncurry weylSpatialTest
  fun_prop

/-- The averaged characteristic function used in the entropy replacement. -/
def weylSpatialAverage (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ)
    (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) : ℂ :=
  ∫ x, weylSpatialTest lo hi a b z x ∂weylSpatialHaar

theorem norm_weylSpatialAverage_le (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ)
    (z : EuclideanSpace ℂ I × EuclideanSpace ℂ J) :
    ‖weylSpatialAverage lo hi a b z‖ ≤ 1 := by
  unfold weylSpatialAverage
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_weylSpatialTest]; simp)

theorem measurable_weylSpatialAverage (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (b : J → ℂ) :
    Measurable (weylSpatialAverage lo hi a b) :=
  ((continuous_weylSpatialTest lo hi a b).measurable.stronglyMeasurable.integral_prod_right'
    (ν := weylSpatialHaar)).measurable

private theorem norm_weylSpatialTest_upper_sub_le (lo : I → Mode) (hi : J → Mode)
    (a : I → ℂ) (b : J → ℂ) (z : EuclideanSpace ℂ I) (w w' : EuclideanSpace ℂ J)
    (x : UnitAddTorus (Fin 3)) :
    ‖weylSpatialTest lo hi a b (z, w) x - weylSpatialTest lo hi a b (z, w') x‖ ≤
      2 * ‖∑ j, (conj ((w - w') j) * b j) * UnitAddTorus.mFourier (-hi j) x‖ := by
  let l := ∑ i, conj (z i) * a i * UnitAddTorus.mFourier (-lo i) x
  let k (v : EuclideanSpace ℂ J) := ∑ j, conj (v j) * b j * UnitAddTorus.mFourier (-hi j) x
  change ‖Complex.exp (Complex.I * ((2 * (l + k w).im : ℝ) : ℂ)) -
    Complex.exp (Complex.I * ((2 * (l + k w').im : ℝ) : ℂ))‖ ≤ _
  refine (norm_exp_imaginary_sub_le (2 * (l + k w).im) (2 * (l + k w').im)).trans ?_
  have hd : k w - k w' = k (w - w') := by
    simp only [k, ← Finset.sum_sub_distrib, PiLp.sub_apply, map_sub, sub_mul]
  rw [← mul_sub, ← Complex.sub_im, add_sub_add_left_eq_sub, hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)

private theorem weylWeightedOrthogonal_norm_sq_le (hi : J → Mode) (hHi : Function.Injective hi)
    (b : J → ℂ) {B : ℝ≥0} (hB : ∀ j, ‖b j‖ ≤ (B : ℝ)) (w : EuclideanSpace ℂ J) :
    (∫ x, ‖∑ j, (conj (w j) * b j) * UnitAddTorus.mFourier (-hi j) x‖ ^ 2 ∂weylSpatialHaar) ≤
      ((B : ℝ) * ‖w‖) ^ 2 := by
  have hNeg : Function.Injective (fun j ↦ -hi j) := fun _ _ he ↦ hHi (neg_injective he)
  rw [integral_weyl_fourier_polynomial_norm_sq _ hNeg (fun j ↦ conj (w j) * b j),
    mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul, Complex.norm_conj, mul_pow, mul_comm ((B : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB j) 2) (sq_nonneg _)

/-- Parseval bounds the upper-mode Lipschitz constant of the periodic
spatial average by twice the maximum upper Fourier weight. -/
theorem lipschitzWith_weylSpatialAverage_upper (lo : I → Mode) (hi : J → Mode)
    (hHi : Function.Injective hi) (a : I → ℂ) (b : J → ℂ) {B : ℝ≥0}
    (hB : ∀ j, ‖b j‖ ≤ (B : ℝ)) (z : EuclideanSpace ℂ I) :
    LipschitzWith (2 * B) (fun w ↦ weylSpatialAverage lo hi a b (z, w)) := by
  apply LipschitzWith.of_dist_le_mul
  intro w w'
  let f := weylSpatialTest lo hi a b (z, w)
  let g := weylSpatialTest lo hi a b (z, w')
  let c (j : J) := conj ((w - w') j) * b j
  let D (x : UnitAddTorus (Fin 3)) := ∑ j, c j * UnitAddTorus.mFourier (-hi j) x
  have hCont (v : EuclideanSpace ℂ J) : Continuous (weylSpatialTest lo hi a b (z, v)) := by
    have hX (k : Mode) : Continuous (UnitAddTorus.mFourier k) := (UnitAddTorus.mFourier k).continuous
    unfold weylSpatialTest
    fun_prop
  have hD : Continuous D := by
    exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (UnitAddTorus.mFourier (-hi j)).continuous)
  have hDiff (x : UnitAddTorus (Fin 3)) : ‖f x - g x‖ ≤ 2 * ‖D x‖ :=
    norm_weylSpatialTest_upper_sub_le lo hi a b z w w' x
  have hD₂ : (∫ x, ‖D x‖ ^ 2 ∂weylSpatialHaar) ≤ ((B : ℝ) * ‖w - w'‖) ^ 2 :=
    weylWeightedOrthogonal_norm_sq_le hi hHi b hB (w - w')
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  change ‖(∫ x, f x ∂weylSpatialHaar) - (∫ x, g x ∂weylSpatialHaar)‖ ≤ _
  rw [← integral_sub ((hCont w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCont w').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    _ ≤ ∫ x, ‖f x - g x‖ ∂weylSpatialHaar := norm_integral_le_integral_norm _
    _ ≤ ∫ x, 2 * ‖D x‖ ∂weylSpatialHaar := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hD.norm.const_mul 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hDiff)
    _ ≤ 2 * ((B : ℝ) * ‖w - w'‖) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (integral_norm_le_sqrt_integral_norm_sq
        (hD.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans ?_
      exact (Real.sqrt_le_sqrt hD₂).trans_eq (Real.sqrt_sq (mul_nonneg B.property (norm_nonneg _)))
    _ = _ := by ring

end
end BoseEinstein

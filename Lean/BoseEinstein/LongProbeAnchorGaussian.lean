import BoseEinstein.SparseFieldSmoothingEndpoint
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian tails for the anchors of a long probe

Every winding displacement is at least as long as its quotient displacement.
The Euclidean comparison with twice the heat time therefore survives wrapping.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

private theorem euclideanHeatDensity_double_time {l : ℝ} (hl : 0 < l) (w : ℝ) :
    euclideanHeatDensity l w = (Real.sqrt 2 * Real.exp (-w ^ 2 / (8 * l))) *
      euclideanHeatDensity (2 * l) w := by
  rw [euclideanHeatDensity, euclideanHeatDensity,
    show 4 * Real.pi * (2 * l) = 2 * (4 * Real.pi * l) by ring,
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
    show -w ^ 2 / (4 * l) = -w ^ 2 / (8 * l) + -w ^ 2 / (4 * (2 * l)) by
      field_simp [hl.ne']
      ring,
    Real.exp_add, mul_inv_rev]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))]

private theorem wrappedGaussianPDF_le_double_time (L : SideLength) {l : ℝ}
    (hl : 0 < l) (z : AddCircle L.val) :
    wrappedGaussianPDF L (2 * l).toNNReal z ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-‖z‖ ^ 2 / (8 * l))) *
        wrappedGaussianPDF L (2 * (2 * l)).toNNReal z := by
  let c := Real.sqrt 2 * Real.exp (-‖z‖ ^ 2 / (8 * l))
  rw [wrappedGaussianPDF, wrappedGaussianPDF, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  let w := liftedCoordinate L z + (n : ℝ) * L.val
  have hw : (w : AddCircle L.val) = z := by
    dsimp only [w]
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      zsmul_zero, add_zero]
    exact (AddCircle.equivIco L.val 0).symm_apply_apply z
  have hNorm : ‖z‖ ≤ |w| := by
    rw [← hw, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hSquare : ‖z‖ ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg z) hNorm 2
  have hTime : 0 ≤ 2 * l := by positivity
  change ENNReal.ofReal (gaussianPDFReal 0 (2 * l).toNNReal w) ≤
    ENNReal.ofReal c * ENNReal.ofReal (gaussianPDFReal 0 (2 * (2 * l)).toNNReal w)
  rw [gaussianPDFReal_eq_euclideanHeatDensity hl.le,
    gaussianPDFReal_eq_euclideanHeatDensity hTime, euclideanHeatDensity_double_time hl,
    ← ENNReal.ofReal_mul (show 0 ≤ c by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (euclideanHeatDensity_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hSquare) (by positivity))

/-- The physical torus heat kernel compared with the normalized kernel at twice
the time. The comparison holds for any heat time and side length. -/
theorem freeTorusHeatKernel_le_double_time (L : SideLength) {l : ℝ}
    (hl : 0 < l) (x y : Torus L) :
    freeTorusHeatKernel L l x y ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ 3 *
        Real.exp (-(torusDistance L x y) ^ 2 / (8 * l))) *
        freeTorusHeatKernel L (2 * l) x y := by
  let d (j : Fin 3) := dist (x j) (y j)
  have hExp : (∑ j : Fin 3, -d j ^ 2 / (8 * l)) = -(torusDistance L x y) ^ 2 / (8 * l) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, torusDistance,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  calc
    _ ≤ ∏ j : Fin 3, ENNReal.ofReal (Real.sqrt 2 * Real.exp (-d j ^ 2 / (8 * l))) *
          wrappedGaussianPDF L (2 * (2 * l)).toNNReal (y j - x j) := by
      apply Finset.prod_le_prod
      intro j _
      have hd : d j = ‖y j - x j‖ := (dist_comm _ _).trans (dist_eq_norm _ _)
      rw [hd]
      exact wrappedGaussianPDF_le_double_time L hl _
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hExp]
      rfl

/-- Restricting a heat kernel to anchors farther than `D * sqrt l` costs a
Gaussian factor against a normalized heat kernel at twice the time. -/
theorem freeTorusHeatKernel_anchorTail_le (L : SideLength) {l D : ℝ} (hl : 0 < l)
    (hD : 0 ≤ D) (x y : Torus L) :
    ({y | D * Real.sqrt l < torusDistance L x y} : Set (Torus L)).indicator
        (freeTorusHeatKernel L l x) y ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-D ^ 2 / 8)) *
        freeTorusHeatKernel L (2 * l) x y := by
  by_cases hFar : D * Real.sqrt l < torusDistance L x y
  · rw [indicator_of_mem (show y ∈ {y | D * Real.sqrt l < torusDistance L x y} from hFar)]
    refine (freeTorusHeatKernel_le_double_time L hl x y).trans (mul_le_mul' ?_ le_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg _) _)
    apply Real.exp_le_exp.mpr
    have hSquare := pow_le_pow_left₀ (mul_nonneg hD (Real.sqrt_nonneg l)) hFar.le 2
    rw [mul_pow, Real.sq_sqrt hl.le] at hSquare
    apply (div_le_iff₀ (by positivity : 0 < 8 * l)).mpr
    calc
      _ ≤ -(D ^ 2 * l) := neg_le_neg hSquare
      _ = _ := by ring
  · rw [indicator_of_notMem (show y ∉ {y | D * Real.sqrt l < torusDistance L x y} from hFar)]
    exact zero_le

private theorem freeTorusHeatKernel_le_const_double_time (L : SideLength) {l : ℝ}
    (hl : 0 < l) (x y : Torus L) :
    freeTorusHeatKernel L l x y ≤ ENNReal.ofReal ((Real.sqrt 2) ^ 3) *
      freeTorusHeatKernel L (2 * l) x y := by
  refine (freeTorusHeatKernel_le_double_time L hl x y).trans (mul_le_mul' ?_ le_rfl)
  apply ENNReal.ofReal_le_ofReal
  have hExp : Real.exp (-(torusDistance L x y) ^ 2 / (8 * l)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (pow_nonneg (Real.sqrt_nonneg 2) 3)

/-- Broadening both bridges retains Gaussian decay when either anchor is far.
The factor between the two bridge kernels can be any nonnegative bath weight. -/
theorem freeTorusHeatKernel_anchorPair_le (L : SideLength) {l D : ℝ}
    (hl : 0 < l) (hD : 0 ≤ D) (x y z : Torus L) (bath : ℝ≥0∞)
    (hFar : D * Real.sqrt l < torusDistance L x y ∨ D * Real.sqrt l < torusDistance L x z) :
    freeTorusHeatKernel L l y x * bath * freeTorusHeatKernel L l x z ≤
      ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8)) *
        freeTorusHeatKernel L (2 * l) y x * bath * freeTorusHeatKernel L (2 * l) x z := by
  let C := (Real.sqrt 2) ^ 3
  let decay := Real.exp (-D ^ 2 / 8)
  have hC : 0 ≤ C := pow_nonneg (Real.sqrt_nonneg _) _
  have hScale : ENNReal.ofReal (C * decay) * ENNReal.ofReal C = ENNReal.ofReal (8 * decay) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
    congr 1
    have hSq : C * C = 8 := by
      dsimp only [C]
      rw [← pow_add, show 3 + 3 = 2 * 3 by decide, pow_mul,
        Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    rw [mul_right_comm, hSq]
  have hTail (a : Torus L) (ha : D * Real.sqrt l < torusDistance L x a) :
      freeTorusHeatKernel L l x a ≤ ENNReal.ofReal (C * decay) *
        freeTorusHeatKernel L (2 * l) x a := by
    have h := freeTorusHeatKernel_anchorTail_le L hl hD x a
    rwa [indicator_of_mem (show a ∈ {a | D * Real.sqrt l < torusDistance L x a} from ha)] at h
  rw [freeTorusHeatKernel_symm L l y x, freeTorusHeatKernel_symm L (2 * l) y x, ← hScale]
  rcases hFar with hy | hz
  · refine (mul_le_mul' (mul_le_mul' (hTail y hy) le_rfl)
      (freeTorusHeatKernel_le_const_double_time L hl x z)).trans_eq ?_
    dsimp only [C]
    ac_rfl
  · refine (mul_le_mul' (mul_le_mul' (freeTorusHeatKernel_le_const_double_time L hl x y) le_rfl)
      (hTail z hz)).trans_eq ?_
    dsimp only [C]
    ac_rfl

/-- The mass of any discarded pair integrand with a diagonal-density majorant
is bounded by a single normalized one-body convolution. -/
theorem longProbe_lintegral_farAnchorPair_le (L : SideLength) {l D : ℝ} (hl : 0 < l)
    (hD : 0 ≤ D) (x : Torus L) (density : Torus L → ℝ≥0∞) (hDensity : Measurable density)
    (pair : Torus L → Torus L → ℝ≥0∞) (factor : ℝ≥0∞)
    (hPair : ∀ y z, pair y z ≤ factor * freeTorusHeatKernel L l y x *
      (density y + density z) * freeTorusHeatKernel L l x z)
    (hSupport : ∀ y z, torusDistance L x y ≤ D * Real.sqrt l →
      torusDistance L x z ≤ D * Real.sqrt l → pair y z = 0) :
    (∫⁻ y : Torus L, ∫⁻ z : Torus L, pair y z) ≤
      (2 * (factor * ENNReal.ofReal (8 * Real.exp (-D ^ 2 / 8)))) *
        ∫⁻ y : Torus L, freeTorusHeatKernel L (2 * l) x y * density y := by
  apply sparseField_lintegral_freeHeatEndpointPair_le L (by positivity) x density hDensity pair
  intro y z
  by_cases hFar : D * Real.sqrt l < torusDistance L x y ∨ D * Real.sqrt l < torusDistance L x z
  · have h := freeTorusHeatKernel_anchorPair_le L hl hD x y z (density y + density z) hFar
    exact (hPair y z).trans (by simpa only [mul_assoc] using mul_le_mul' (le_refl factor) h)
  · simp only [not_or, not_lt] at hFar
    rw [hSupport y z hFar.1 hFar.2]
    exact zero_le

end
end BoseEinstein

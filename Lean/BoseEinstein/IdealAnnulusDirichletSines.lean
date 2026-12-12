import BoseEinstein.Occupation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dirichlet sine waves on a cell interval

The normalized sine waves and their derivatives have diagonal overlaps
on the interval. The sine waves vanish linearly at both endpoints.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The one-dimensional momentum of the sine mode with integer index `k`. -/
def dirichletFrequency (L : SideLength) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / L.val

/-- The normalized sine wave on the cell interval. -/
def dirichletSineWave (L : SideLength) (k : ℤ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L.val) * Real.sin (dirichletFrequency L k * x)

private theorem dirichletFrequency_mul_side (L : SideLength) (k : ℤ) :
    dirichletFrequency L k * L.val = (k : ℝ) * Real.pi := by
  rw [dirichletFrequency, div_mul_cancel₀ _ L.property.ne']

@[simp] theorem dirichletSineWave_zero (L : SideLength) (k : ℤ) : dirichletSineWave L k 0 = 0 := by
  simp only [dirichletSineWave, mul_zero, Real.sin_zero]

@[simp] theorem dirichletSineWave_side (L : SideLength) (k : ℤ) : dirichletSineWave L k L.val = 0 := by
  simp only [dirichletSineWave, dirichletFrequency_mul_side, Real.sin_int_mul_pi, mul_zero]

theorem hasDerivAt_dirichletSineWave (L : SideLength) (k : ℤ) (x : ℝ) :
    HasDerivAt (dirichletSineWave L k)
      (Real.sqrt (2 / L.val) * (Real.cos (dirichletFrequency L k * x) * dirichletFrequency L k)) x := by
  exact (((hasDerivAt_id x).const_mul (dirichletFrequency L k)).sin.const_mul _).congr_deriv
    (by simp only [mul_one, id_eq])

theorem deriv_dirichletSineWave (L : SideLength) (k : ℤ) (x : ℝ) :
    deriv (dirichletSineWave L k) x =
      Real.sqrt (2 / L.val) * (Real.cos (dirichletFrequency L k * x) * dirichletFrequency L k) :=
  (hasDerivAt_dirichletSineWave L k x).deriv

theorem norm_deriv_dirichletSineWave_le (L : SideLength) (k : ℤ) (x : ℝ) :
    ‖deriv (dirichletSineWave L k) x‖ ≤ Real.sqrt (2 / L.val) * |dirichletFrequency L k| := by
  rw [deriv_dirichletSineWave, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    (Real.sqrt_nonneg _)

/-- The wave is bounded by a multiple of the distance from either cell endpoint. -/
theorem abs_dirichletSineWave_le_of_endpoint (L : SideLength) (k : ℤ) (x y : ℝ) (hy : y = 0 ∨ y = L.val) :
    |dirichletSineWave L k x| ≤ Real.sqrt (2 / L.val) * |dirichletFrequency L k| * |x - y| := by
  have hzero : dirichletSineWave L k y = 0 := by
    rcases hy with h | h <;> simp only [h, dirichletSineWave_zero, dirichletSineWave_side]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (fun z _ ↦ (hasDerivAt_dirichletSineWave L k z).differentiableAt)
    (fun z _ ↦ norm_deriv_dirichletSineWave_le L k z) convex_univ (mem_univ y) (mem_univ x)
  simpa only [hzero, sub_zero, Real.norm_eq_abs] using h

private theorem integral_dirichletCos (L : SideLength) (k : ℤ) :
    (∫ x in 0..L.val, Real.cos (dirichletFrequency L k * x)) = if k = 0 then L.val else 0 := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    simp only [hk, dirichletFrequency, Int.cast_zero, zero_mul, zero_div,
      Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  · have hFreq : dirichletFrequency L k ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero) L.property.ne'
    rw [ite_eq_right hk, intervalIntegral.integral_comp_mul_left Real.cos hFreq, mul_zero,
      dirichletFrequency_mul_side, integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]

private theorem integral_dirichletWaves_mul {sine : Bool} (L : SideLength) {k l : ℤ}
    (hk : 0 < k) (hl : 0 < l) :
    let f := if sine then Real.sin else Real.cos
    (∫ x in 0..L.val, f (dirichletFrequency L k * x) * f (dirichletFrequency L l * x)) =
      if k = l then L.val / 2 else 0 := by
  let g (m : ℤ) (x : ℝ) := Real.cos (dirichletFrequency L m * x)
  have hg (m : ℤ) : IntervalIntegrable (g m) volume 0 L.val :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hplus : k + l ≠ 0 := (Int.add_pos hk hl).ne'
  have hsub (x : ℝ) : dirichletFrequency L (k - l) * x =
      dirichletFrequency L k * x - dirichletFrequency L l * x := by
    unfold dirichletFrequency
    push_cast
    ring
  have hadd (x : ℝ) : dirichletFrequency L (k + l) * x =
      dirichletFrequency L k * x + dirichletFrequency L l * x := by
    unfold dirichletFrequency
    push_cast
    ring
  have hC : (∫ x in 0..L.val, g (k - l) x) = if k = l then L.val else 0 := by
    dsimp only [g]
    simp only [integral_dirichletCos, sub_eq_zero]
  have hS : (∫ x in 0..L.val, g (k + l) x) = 0 := by
    dsimp only [g]
    rw [integral_dirichletCos, ite_eq_right hplus]
  cases sine
  · change (∫ x in 0..L.val, Real.cos (dirichletFrequency L k * x) *
      Real.cos (dirichletFrequency L l * x)) = _
    have heq (x : ℝ) : Real.cos (dirichletFrequency L k * x) *
        Real.cos (dirichletFrequency L l * x) = (g (k - l) x + g (k + l) x) / 2 := by
      dsimp only [g]
      rw [hsub, hadd, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [heq, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (hg _) (hg _), hC, hS, add_zero]
    split <;> ring
  · change (∫ x in 0..L.val, Real.sin (dirichletFrequency L k * x) *
      Real.sin (dirichletFrequency L l * x)) = _
    have heq (x : ℝ) : Real.sin (dirichletFrequency L k * x) *
        Real.sin (dirichletFrequency L l * x) = (g (k - l) x - g (k + l) x) / 2 := by
      dsimp only [g]
      rw [hsub, hadd, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [heq, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (hg _) (hg _), hC, hS, sub_zero]
    split <;> ring

/-- Distinct positive Dirichlet sine modes are orthogonal and normalized. -/
theorem integral_dirichletSineWave_mul (L : SideLength) {k l : ℤ} (hk : 0 < k) (hl : 0 < l) :
    (∫ x in 0..L.val, dirichletSineWave L k x * dirichletSineWave L l x) =
      if k = l then 1 else 0 := by
  have h : (∫ x in 0..L.val, Real.sin (dirichletFrequency L k * x) *
      Real.sin (dirichletFrequency L l * x)) = if k = l then L.val / 2 else 0 :=
    integral_dirichletWaves_mul (sine := true) L hk hl
  unfold dirichletSineWave
  have heq (x : ℝ) :
      Real.sqrt (2 / L.val) * Real.sin (dirichletFrequency L k * x) *
        (Real.sqrt (2 / L.val) * Real.sin (dirichletFrequency L l * x)) =
      (Real.sqrt (2 / L.val)) ^ 2 *
        (Real.sin (dirichletFrequency L k * x) * Real.sin (dirichletFrequency L l * x)) := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, Real.sq_sqrt (div_nonneg (by norm_num) L.property.le), h]
  split
  · field_simp [L.property.ne']
  · rw [mul_zero]

/-- The derivative overlaps have the same diagonal form, with the
frequency squared as the corresponding kinetic energy. -/
theorem integral_deriv_dirichletSineWave_mul (L : SideLength) {k l : ℤ} (hk : 0 < k) (hl : 0 < l) :
    (∫ x in 0..L.val, deriv (dirichletSineWave L k) x * deriv (dirichletSineWave L l) x) =
      if k = l then dirichletFrequency L k ^ 2 else 0 := by
  have h : (∫ x in 0..L.val, Real.cos (dirichletFrequency L k * x) *
      Real.cos (dirichletFrequency L l * x)) = if k = l then L.val / 2 else 0 :=
    integral_dirichletWaves_mul (sine := false) L hk hl
  simp_rw [deriv_dirichletSineWave]
  have heq (x : ℝ) :
      Real.sqrt (2 / L.val) * (Real.cos (dirichletFrequency L k * x) * dirichletFrequency L k) *
        (Real.sqrt (2 / L.val) * (Real.cos (dirichletFrequency L l * x) * dirichletFrequency L l)) =
      ((Real.sqrt (2 / L.val)) ^ 2 * dirichletFrequency L k * dirichletFrequency L l) *
        (Real.cos (dirichletFrequency L k * x) * Real.cos (dirichletFrequency L l * x)) := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, Real.sq_sqrt (div_nonneg (by norm_num) L.property.le), h]
  split
  · rename_i heq
    rw [heq]
    field_simp [L.property.ne']
  · rw [mul_zero]

end
end BoseEinstein

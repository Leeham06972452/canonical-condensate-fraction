import BoseEinstein.LocalNeumannSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Neumann modes and the gradient form

The endpoint condition removes the boundary terms when a differentiated
cosine is paired with a smooth test. The identity also applies to
complex-valued tests and to tests taking values in a real normed space.
-/

namespace BoseEinstein

open MeasureTheory
open scoped Interval

noncomputable section

/-- A cosine is an eigenfunction of the gradient form on its interval.
The test function has no prescribed boundary values. -/
theorem localNeumannCosine_gradient_pairing
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) (f : ℝ → F)
    (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) :
    (∫ t in a..(a + l), deriv (localNeumannCosine a l n) t • deriv f t) =
      (Real.pi * (n : ℝ) / l) ^ 2 • ∫ t in a..(a + l), localNeumannCosine a l n t • f t := by
  have hcd : Differentiable ℝ (deriv (localNeumannCosine a l n)) := by
    rw [deriv_localNeumannCosine_eq]
    fun_prop
  have hc' : Continuous (deriv (deriv (localNeumannCosine a l n))) := by
    rw [show deriv (deriv (localNeumannCosine a l n)) =
      (fun t ↦ -(Real.pi * (n : ℝ) / l) ^ 2 * localNeumannCosine a l n t) from
      funext (deriv_deriv_localNeumannCosine a l n)]
    exact continuous_const.mul (continuous_localNeumannCosine a l n)
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := a) (b := a + l)
    (fun t _ ↦ (hcd t).hasDerivAt) (fun t _ ↦ (hfd t).hasDerivAt)
    (hc'.intervalIntegrable a (a + l)) (hfc.intervalIntegrable a (a + l))
  simpa only [deriv_localNeumannCosine_upper a hl, deriv_localNeumannCosine_lower, zero_smul,
    sub_zero, zero_sub, deriv_deriv_localNeumannCosine, neg_mul, neg_smul, mul_smul,
    intervalIntegral.integral_neg, intervalIntegral.integral_smul, neg_neg] using h

/-- Distinct cosine modes are orthogonal on the interval. -/
theorem localNeumannCosine_orthogonal (a : ℝ) {l : ℝ} (hl : 0 < l)
    {m n : ℕ} (hmn : m ≠ n) :
    (∫ t in a..(a + l), localNeumannCosine a l m t * localNeumannCosine a l n t) = 0 := by
  have hm := localNeumannCosine_gradient_pairing a hl m (localNeumannCosine a l n)
    (fun t ↦ (hasDerivAt_localNeumannCosine a l n t).differentiableAt)
    (continuous_deriv_localNeumannCosine a l n)
  have hn := localNeumannCosine_gradient_pairing a hl n (localNeumannCosine a l m)
    (fun t ↦ (hasDerivAt_localNeumannCosine a l m t).differentiableAt)
    (continuous_deriv_localNeumannCosine a l m)
  simp only [smul_eq_mul] at hm hn
  have hd : (Real.pi * (m : ℝ) / l) ^ 2 ≠ (Real.pi * (n : ℝ) / l) ^ 2 := by
    have hm₀ : 0 ≤ Real.pi * (m : ℝ) / l :=
      div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m)) hl.le
    have hn₀ : 0 ≤ Real.pi * (n : ℝ) / l :=
      div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) hl.le
    intro he
    have hEq : Real.pi * (m : ℝ) / l = Real.pi * (n : ℝ) / l :=
      ((sq_le_sq₀ hm₀ hn₀).1 he.le).antisymm ((sq_le_sq₀ hn₀ hm₀).1 he.ge)
    have hMul : Real.pi * (m : ℝ) = Real.pi * (n : ℝ) := by
      simpa only [div_mul_cancel₀ _ hl.ne'] using congrArg (fun t : ℝ ↦ t * l) hEq
    exact hmn (Nat.cast_injective (mul_left_cancel₀ Real.pi_ne_zero hMul))
  have hd' : (Real.pi * (m : ℝ) / l) ^ 2 - (Real.pi * (n : ℝ) / l) ^ 2 ≠ 0 :=
    sub_ne_zero.mpr hd
  have h₁ : (∫ t in a..(a + l), deriv (localNeumannCosine a l n) t *
      deriv (localNeumannCosine a l m) t) =
      ∫ t in a..(a + l), deriv (localNeumannCosine a l m) t *
        deriv (localNeumannCosine a l n) t := by
    simp only [mul_comm]
  have h₂ : (∫ t in a..(a + l), localNeumannCosine a l n t *
      localNeumannCosine a l m t) =
      ∫ t in a..(a + l), localNeumannCosine a l m t * localNeumannCosine a l n t := by
    simp only [mul_comm]
  rw [h₁, h₂, hm] at hn
  exact (mul_eq_zero.mp (by rw [sub_mul, hn, sub_self] :
    ((Real.pi * (m : ℝ) / l) ^ 2 - (Real.pi * (n : ℝ) / l) ^ 2) *
       (∫ t in a..(a + l), localNeumannCosine a l m t * localNeumannCosine a l n t) = 0)).resolve_left hd'

private theorem integral_localNeumannCosine_eq_zero (a : ℝ) {l : ℝ} (hl : 0 < l)
    {n : ℕ} (hn : n ≠ 0) :
    (∫ t in a..(a + l), localNeumannCosine a l n t) = 0 := by
  let w : ℝ := Real.pi * (n : ℝ) / l
  have hw : w ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.2 hn)) hl.ne'
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.sin (w * (s - a)) / w)
      (localNeumannCosine a l n t) t := by
    have h : HasDerivAt (fun s : ℝ ↦ w * (s - a)) w t := by
      simpa only [mul_one, id_eq] using (((hasDerivAt_id t).sub_const a).const_mul w)
    change HasDerivAt (fun s : ℝ ↦ Real.sin (w * (s - a)) / w)
      (Real.cos (w * (t - a))) t
    simpa only [mul_div_cancel_right₀ _ hw] using h.sin.div_const w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((continuous_localNeumannCosine a l n).intervalIntegrable a (a + l))]
  have hend : w * l = (n : ℝ) * Real.pi := by
    dsimp [w]
    rw [div_mul_cancel₀ _ hl.ne', mul_comm]
  simp only [add_sub_cancel_left, hend, Real.sin_nat_mul_pi, zero_div, sub_self,
    mul_zero, Real.sin_zero]

/-- The squared L² norm on the interval, including its constant mode. -/
def localNeumannCosineNormSq (l : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then l else l / 2

theorem localNeumannCosineNormSq_pos {l : ℝ} (hl : 0 < l) (n : ℕ) :
    0 < localNeumannCosineNormSq l n := by
  unfold localNeumannCosineNormSq
  split
  · exact hl
  · exact div_pos hl (by norm_num)

theorem integral_localNeumannCosine_sq (a : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    (∫ t in a..(a + l), localNeumannCosine a l n t ^ 2) = localNeumannCosineNormSq l n := by
  by_cases hn : n = 0
  · simp [hn, localNeumannCosineNormSq, localNeumannCosine, intervalIntegral.integral_const]
  have h₂ : 2 * n ≠ 0 := mul_ne_zero (by decide) hn
  have hcos (t : ℝ) : localNeumannCosine a l n t ^ 2 =
      (1 + localNeumannCosine a l (2 * n) t) * (2 : ℝ)⁻¹ := by
    unfold localNeumannCosine
    have harg : Real.pi * ((2 * n : ℕ) : ℝ) / l * (t - a) =
        2 * (Real.pi * (n : ℝ) / l * (t - a)) := by push_cast; ring
    rw [harg, Real.cos_two_mul]
    ring
  simp_rw [hcos]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _)
    ((continuous_localNeumannCosine a l (2 * n)).intervalIntegrable _ _),
    integral_localNeumannCosine_eq_zero a hl h₂]
  simp [localNeumannCosineNormSq, hn, intervalIntegral.integral_const, div_eq_mul_inv]

/-- The Neumann cosine basis functions scaled to unit interval L² norm. -/
def normalizedLocalNeumannCosine (a l : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (localNeumannCosineNormSq l n))⁻¹ * localNeumannCosine a l n t

theorem integral_normalizedLocalNeumannCosine_mul (a : ℝ) {l : ℝ} (hl : 0 < l)
    (m n : ℕ) :
    (∫ t in a..(a + l), normalizedLocalNeumannCosine a l m t *
        normalizedLocalNeumannCosine a l n t) = if m = n then 1 else 0 := by
  unfold normalizedLocalNeumannCosine
  have h (t : ℝ) : (Real.sqrt (localNeumannCosineNormSq l m))⁻¹ * localNeumannCosine a l m t *
      ((Real.sqrt (localNeumannCosineNormSq l n))⁻¹ * localNeumannCosine a l n t) =
        ((Real.sqrt (localNeumannCosineNormSq l m))⁻¹ *
          (Real.sqrt (localNeumannCosineNormSq l n))⁻¹) *
          (localNeumannCosine a l m t * localNeumannCosine a l n t) := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  by_cases he : m = n
  · subst n
    simp only [↓reduceIte, ← sq, integral_localNeumannCosine_sq a hl, inv_pow,
      Real.sq_sqrt (localNeumannCosineNormSq_pos hl m).le,
      inv_mul_cancel₀ (localNeumannCosineNormSq_pos hl m).ne']
  · rw [ite_eq_right he, localNeumannCosine_orthogonal a hl he, mul_zero]

theorem integral_deriv_normalizedLocalNeumannCosine_mul (a : ℝ) {l : ℝ} (hl : 0 < l)
    (m n : ℕ) :
    (∫ t in a..(a + l), deriv (normalizedLocalNeumannCosine a l m) t *
        deriv (normalizedLocalNeumannCosine a l n) t) =
        if m = n then (Real.pi * (m : ℝ) / l) ^ 2 else 0 := by
  let s (i : ℕ) : ℝ := (Real.sqrt (localNeumannCosineNormSq l i))⁻¹
  have hderiv (i : ℕ) (t : ℝ) : deriv (normalizedLocalNeumannCosine a l i) t =
      s i * deriv (localNeumannCosine a l i) t :=
    deriv_const_mul (s i) (hasDerivAt_localNeumannCosine a l i t).differentiableAt
  let f := normalizedLocalNeumannCosine a l n
  have hd : Differentiable ℝ f := fun t ↦
    ((hasDerivAt_localNeumannCosine a l n t).const_mul (s n)).differentiableAt
  have hc : Continuous (deriv f) := by
    change Continuous (deriv (normalizedLocalNeumannCosine a l n))
    rw [show deriv (normalizedLocalNeumannCosine a l n) = _ from funext (hderiv n)]
    exact continuous_const.mul (continuous_deriv_localNeumannCosine a l n)
  have h := localNeumannCosine_gradient_pairing a hl m f hd hc
  simp only [smul_eq_mul] at h
  change (∫ t in a..(a + l), deriv (normalizedLocalNeumannCosine a l m) t * deriv f t) = _
  simp_rw [hderiv m, mul_assoc, intervalIntegral.integral_const_mul, h]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  simp only [← mul_assoc]
  change (Real.pi * (m : ℝ) / l) ^ 2 *
      (∫ t in a..(a + l), normalizedLocalNeumannCosine a l m t * f t) = _
  rw [integral_normalizedLocalNeumannCosine_mul a hl]
  split <;> simp

end

end BoseEinstein


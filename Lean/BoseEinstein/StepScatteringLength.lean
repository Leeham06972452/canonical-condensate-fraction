import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt

/-!
# The scattering length of a bounded step barrier

The regular reduced radial solution matches the normalized exterior
solution in value and derivative. The step scattering length approaches
the core radius as the barrier height tends to infinity.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The scattering length of a spherical step with interior reduced
equation (g''=k^2 g). -/
def stepScatteringLength (a k : ℝ) : ℝ :=
  a - Real.tanh (k * a) / k

/-- The regular interior reduced radial wave (r f(r)), normalized so
that its derivative at the edge of the step is one. -/
def regularStepReducedWave (a k r : ℝ) : ℝ :=
  Real.sinh (k * r) / (k * Real.cosh (k * a))

private theorem tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  let g (r : ℝ) := r * Real.cosh r - Real.sinh r
  have hg (r : ℝ) : HasDerivAt g (r * Real.sinh r) r := by
    have h := ((hasDerivAt_id r).mul (Real.hasDerivAt_cosh r)).sub (Real.hasDerivAt_sinh r)
    change HasDerivAt ((id * Real.cosh) - Real.sinh) (r * Real.sinh r) r
    exact h.congr_deriv (by simp)
  have hMono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by dsimp only [g]; fun_prop) ?_
    intro r hr
    rw [interior_Ici] at hr
    rw [(hg r).deriv]
    exact mul_pos hr (Real.sinh_pos_iff.2 hr)
  have h : g 0 < g x := hMono (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  have h₀ : g 0 = 0 := by simp [g]
  rw [h₀] at h
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (div_lt_iff₀ (Real.cosh_pos x)).2 (sub_pos.1 h)

private theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

theorem stepScatteringLength_pos_lt {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < stepScatteringLength a k ∧ stepScatteringLength a k < a := by
  unfold stepScatteringLength
  exact ⟨sub_pos.2 ((div_lt_iff₀ hk).2 ((tanh_lt_self_of_pos (mul_pos hk ha)).trans_eq (mul_comm k a))),
    sub_lt_self _ (div_pos (tanh_pos_of_pos (mul_pos hk ha)) hk)⟩

theorem regularStepReducedWave_at_zero (a k : ℝ) : regularStepReducedWave a k 0 = 0 := by
  simp [regularStepReducedWave]

theorem regularStepReducedWave_at_edge (a k : ℝ) :
    regularStepReducedWave a k a = a - stepScatteringLength a k := by
  rw [show a - stepScatteringLength a k = Real.tanh (k * a) / k by unfold stepScatteringLength; ring,
    regularStepReducedWave, Real.tanh_eq_sinh_div_cosh,
    div_div, mul_comm (Real.cosh (k * a)) k]

theorem hasDerivAt_regularStepReducedWave (a k : ℝ) (hk : k ≠ 0) (r : ℝ) :
    HasDerivAt (regularStepReducedWave a k) (Real.cosh (k * r) / Real.cosh (k * a)) r := by
  have h := (Real.hasDerivAt_sinh (k * r)).comp r ((hasDerivAt_id r).const_mul k)
  have h' : HasDerivAt (fun x : ℝ ↦ Real.sinh (k * x)) (Real.cosh (k * r) * k) r := by
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hEq : (Real.cosh (k * r) * k) / (k * Real.cosh (k * a)) = Real.cosh (k * r) / Real.cosh (k * a) := by
    field_simp [hk, (Real.cosh_pos (k * a)).ne']
  exact (h'.div_const _).congr_deriv hEq

theorem deriv_regularStepReducedWave_at_edge (a k : ℝ) (hk : k ≠ 0) :
    deriv (regularStepReducedWave a k) a = 1 := by
  rw [(hasDerivAt_regularStepReducedWave a k hk a).deriv, div_self (Real.cosh_pos (k * a)).ne']

theorem regularStepReducedWave_second_derivative (a k : ℝ) (hk : k ≠ 0) (r : ℝ) :
    deriv (deriv (regularStepReducedWave a k)) r = k ^ 2 * regularStepReducedWave a k r := by
  have heq : deriv (regularStepReducedWave a k) = fun r ↦ Real.cosh (k * r) / Real.cosh (k * a) :=
    funext fun r ↦ (hasDerivAt_regularStepReducedWave a k hk r).deriv
  rw [heq]
  have h := ((Real.hasDerivAt_cosh (k * r)).comp r ((hasDerivAt_id r).const_mul k)).div_const (Real.cosh (k * a))
  have h₁ : deriv (fun x : ℝ ↦ Real.cosh (k * x) / Real.cosh (k * a)) r =
      (Real.sinh (k * r) * k) / Real.cosh (k * a) := by
    simpa only [Function.comp_def, id_eq, mul_one] using h.deriv
  rw [h₁, regularStepReducedWave]
  field_simp [hk, (Real.cosh_pos (k * a)).ne']

theorem tendsto_stepScatteringLength (a : ℝ) (ha : 0 < a) :
    Tendsto (stepScatteringLength a) atTop (𝓝 a) := by
  have h : Tendsto (fun k : ℝ ↦ Real.tanh (k * a) / k) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact div_nonneg (tanh_pos_of_pos (mul_pos hk ha)).le hk.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.tanh_lt_one _).le hk.le
  change Tendsto (fun k : ℝ ↦ a - Real.tanh (k * a) / k) atTop (𝓝 a)
  simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub h

/-- The physical step (M,mathbf{1}_{|x|<a}) has reduced equation
(g''=(M/2)g) and therefore this scattering length. -/
def boundedBarrierScatteringLength (a M : ℝ) : ℝ :=
  stepScatteringLength a (Real.sqrt (M / 2))

theorem boundedBarrierScatteringLength_pos_lt {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    0 < boundedBarrierScatteringLength a M ∧ boundedBarrierScatteringLength a M < a :=
  stepScatteringLength_pos_lt ha (Real.sqrt_pos.2 (div_pos hM (by norm_num)))

theorem tendsto_boundedBarrierScatteringLength {a : ℝ} (ha : 0 < a) :
    Tendsto (boundedBarrierScatteringLength a) atTop (𝓝 a) :=
  (tendsto_stepScatteringLength a ha).comp
    (Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).2 tendsto_id))

end
end BoseEinstein

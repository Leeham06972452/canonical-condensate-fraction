import BoseEinstein.BoundedRepulsionScattering
import BoseEinstein.HardSphereStepComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The scattering length of the physical step repulsion

The bounded-potential Volterra solution has the hyperbolic sine series
inside the step. Its exterior slope is the hyperbolic cosine at the
edge. This identifies the soft barrier used on the hard-sphere sector
with the radial scattering length of the physical interaction.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped Interval

noncomputable section

private theorem scatteringReducedTerm_eq_on_step {q : ℝ → ℝ} {a k : ℝ}
    (hStep : ∀ t ∈ Ioo 0 a, q t = k ^ 2) (n : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 a) :
    scatteringReducedTerm q n r =
      (k ^ 2) ^ n * r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  induction n generalizing r with
  | zero =>
    simp [scatteringReducedTerm]
  | succ n ih =>
    let p := 2 * n + 1
    let A := (k ^ 2) ^ (n + 1)
    have hInner (s : ℝ) (hs : s ∈ Icc 0 r) :
        (∫ t in 0..s, q t * scatteringReducedTerm q n t) =
          A * s ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      rw [← integral_monomial_factorial]
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1
      intro t ht
      have hta : t < a := ht.2.trans_le (hs.2.trans hr.2)
      change q t * scatteringReducedTerm q n t = A * t ^ p / (p.factorial : ℝ)
      rw [hStep t ⟨ht.1, hta⟩, ih ⟨ht.1.le, hta.le⟩]
      dsimp only [A, p]
      rw [pow_succ (k ^ 2)]
      ring
    rw [show 2 * (n + 1) + 1 = p + 1 + 1 by dsimp only [p]; omega,
      ← integral_monomial_factorial]
    change (∫ s in 0..r, (∫ t in 0..s, q t * scatteringReducedTerm q n t)) =
      ∫ s in 0..r, A * s ^ (p + 1) / ((p + 1).factorial : ℝ)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    exact hInner

private theorem scatteringReducedSolution_eq_sinh_on_step {q : ℝ → ℝ} {a k : ℝ}
    (hk : k ≠ 0) (hStep : ∀ t ∈ Ioo 0 a, q t = k ^ 2) {r : ℝ} (hr : r ∈ Icc 0 a) :
    scatteringReducedSolution q r = Real.sinh (k * r) / k := by
  rw [scatteringReducedSolution, Real.sinh_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro n
  rw [scatteringReducedTerm_eq_on_step hStep n hr, mul_pow, ← pow_mul k 2 n, pow_succ k (2 * n)]
  field_simp [hk]

private theorem scatteringReducedPrimitive_eq_cosh_at_step {q : ℝ → ℝ} {a k : ℝ}
    (ha : 0 ≤ a) (hk : k ≠ 0) (hStep : ∀ t ∈ Ioo 0 a, q t = k ^ 2) :
    scatteringReducedPrimitive q a = Real.cosh (k * a) - 1 := by
  let f (t : ℝ) := Real.cosh (k * t)
  let f' (t : ℝ) := Real.sinh (k * t) * k
  have hD (t : ℝ) : HasDerivAt f (f' t) t := by
    have h := (Real.hasDerivAt_cosh (k * t)).comp t ((hasDerivAt_id t).const_mul k)
    simpa only [f, f', Function.comp_def, id_eq, mul_one] using h
  have hCont : Continuous f' := (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul continuous_const
  calc
    scatteringReducedPrimitive q a = ∫ t in 0..a, f' t := by
      apply intervalIntegral.integral_congr_Ioo_of_le ha
      intro t ht
      change q t * scatteringReducedSolution q t = Real.sinh (k * t) * k
      rw [hStep t ht, scatteringReducedSolution_eq_sinh_on_step hk hStep ⟨ht.1.le, ht.2.le⟩]
      field_simp
    _ = f a - f 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
      (hCont.intervalIntegrable _ _)
    _ = _ := by simp [f]

private theorem scatteringLengthOfReducedSolution_eq_step {q : ℝ → ℝ} {a k : ℝ}
    (ha : 0 ≤ a) (hk : k ≠ 0) (hStep : ∀ t ∈ Ioo 0 a, q t = k ^ 2) :
    scatteringLengthOfReducedSolution q a = stepScatteringLength a k := by
  rw [scatteringLengthOfReducedSolution, scatteringReducedSolution_eq_sinh_on_step hk hStep ⟨ha, le_rfl⟩,
    scatteringReducedPrimitive_eq_cosh_at_step ha hk hStep, add_sub_cancel, stepScatteringLength,
    Real.tanh_eq_sinh_div_cosh, div_div, div_div, mul_comm (Real.cosh (k * a)) k]

/-- The explicit step scattering length agrees with the general
bounded-repulsion definition for the actual spherical potential. -/
theorem boundedStepRepulsion_scatteringLength {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    (boundedStepRepulsion a M ha hM).scatteringLength = boundedBarrierScatteringLength a M := by
  let V (r : ℝ) := rescaledKineticCoefficient * (boundedStepRepulsion a M ha hM).radialValue r
  let k := Real.sqrt (M / 2)
  have hPos : 0 < k := Real.sqrt_pos.mpr (div_pos hM (by norm_num))
  have hSq : k ^ 2 = M / 2 := Real.sq_sqrt (div_nonneg hM.le (by norm_num))
  change scatteringLengthOfReducedSolution (scatteringReducedCoefficient V) a = stepScatteringLength a k
  apply scatteringLengthOfReducedSolution_eq_step ha.le hPos.ne'
  intro r hr
  have hNorm : ‖r • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = r := by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, Real.norm_of_nonneg hr.1.le]
  have hR : (boundedStepRepulsion a M ha hM).radialValue r = M := by
    change (if ‖r • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ < a then M else 0) = M
    rw [hNorm, ite_eq_left hr.2]
  rw [scatteringReducedCoefficient, hSq]
  dsimp only [V]
  rw [hR]
  field_simp [rescaledKineticCoefficient_pos.ne']

end
end BoseEinstein

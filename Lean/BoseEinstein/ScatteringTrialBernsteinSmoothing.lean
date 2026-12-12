import BoseEinstein.ScatteringTrialBoundedDerivative
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Positive smooth approximation of a continuous radial derivative

The Bernstein polynomials preserve the range of a continuous radial
derivative. The endpoint tapers make the primitive constant near the
origin and beyond the cutoff while preserving the same uniform bound.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology unitInterval BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def scaledRadialCoordinate (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : I :=
  ⟨r / R, div_nonneg hr.1 hR.le, (div_le_one hR).2 hr.2⟩

private def radialBernsteinPolynomial (R : ℝ) (g : C(I, ℝ)) (k : ℕ) (r : ℝ) : ℝ :=
  ∑ i : Fin (k + 1), (k.choose i : ℝ) * (r / R) ^ (i : ℕ) *
    (1 - r / R) ^ (k - i) * g (bernstein.z i)

private theorem radialBernsteinPolynomial_eq (R : ℝ) (g : C(I, ℝ)) (k : ℕ)
    (hR : 0 < R) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    radialBernsteinPolynomial R g k r = bernsteinApproximation k g (scaledRadialCoordinate R hR r hr) := by
  simp only [radialBernsteinPolynomial, bernsteinApproximation.apply, bernstein_apply, scaledRadialCoordinate,
    smul_eq_mul]

/-- The tapered polynomial approximation is smooth at the origin
and throughout the positive-radius region. -/
def scatteringTrialBernsteinGradient (R : ℝ) (g : C(I, ℝ)) (k : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((k : ℝ) + 1) * r - 1) * Real.smoothTransition (((k : ℝ) + 1) * (R - r)) *
    radialBernsteinPolynomial R g k r

theorem scatteringTrialBernsteinGradient_zero_of_le (R : ℝ) (g : C(I, ℝ)) (k : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((k : ℝ) + 1)) : scatteringTrialBernsteinGradient R g k r = 0 := by
  rw [scatteringTrialBernsteinGradient, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_), zero_mul, zero_mul]
  simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).1 hr

theorem scatteringTrialBernsteinGradient_zero_of_ge (R : ℝ) (g : C(I, ℝ)) (k : ℕ) {r : ℝ}
    (hr : R ≤ r) : scatteringTrialBernsteinGradient R g k r = 0 := by
  rw [scatteringTrialBernsteinGradient, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hr)), mul_zero, zero_mul]

theorem contDiff_scatteringTrialBernsteinGradient (R : ℝ) (g : C(I, ℝ)) (k : ℕ) :
    ContDiff ℝ smoothOrder (scatteringTrialBernsteinGradient R g k) := by
  unfold scatteringTrialBernsteinGradient
  refine (show ContDiff ℝ smoothOrder (fun r : ℝ ↦ Real.smoothTransition (((k : ℝ) + 1) * r - 1) *
      Real.smoothTransition (((k : ℝ) + 1) * (R - r))) by fun_prop).mul ?_
  unfold radialBernsteinPolynomial
  apply ContDiff.sum
  intro i _
  fun_prop

theorem scatteringTrialBernsteinGradient_mem_Icc {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (g : C(I, ℝ)) (hg : ∀ x, g x ∈ Icc (0 : ℝ) C) (k : ℕ) (r : ℝ) :
    scatteringTrialBernsteinGradient R g k r ∈ Icc (0 : ℝ) C := by
  by_cases hHi : R ≤ r
  · rw [scatteringTrialBernsteinGradient_zero_of_ge R g k hHi]
    exact ⟨le_rfl, hC⟩
  · by_cases hLo : r ≤ 0
    · rw [scatteringTrialBernsteinGradient_zero_of_le R g k (hLo.trans (by positivity))]
      exact ⟨le_rfl, hC⟩
    · let x := scaledRadialCoordinate R hR r ⟨le_of_not_ge hLo, le_of_not_ge hHi⟩
      have hEq : radialBernsteinPolynomial R g k r = bernsteinApproximation k g x :=
        radialBernsteinPolynomial_eq R g k hR _
      have hB : bernsteinApproximation k g x ∈ Icc (0 : ℝ) C := by
        rw [bernsteinApproximation.apply]
        refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg bernstein_nonneg (hg _).1, ?_⟩
        calc
          _ ≤ ∑ i : Fin (k + 1), bernstein k i x * C :=
            Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hg _).2 bernstein_nonneg)
          _ = C := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
      unfold scatteringTrialBernsteinGradient
      rw [hEq]
      have h₁ := Real.smoothTransition.nonneg (((k : ℝ) + 1) * r - 1)
      have h₂ := Real.smoothTransition.nonneg (((k : ℝ) + 1) * (R - r))
      have hProd := (mul_le_of_le_one_right h₁ (Real.smoothTransition.le_one (((k : ℝ) + 1) * (R - r)))).trans
        (Real.smoothTransition.le_one _)
      exact ⟨mul_nonneg (mul_nonneg h₁ h₂) hB.1, (mul_le_of_le_one_left hB.1 hProd).trans hB.2⟩

private theorem eventually_mul_add_one_ge {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M ≤ ((k : ℝ) + 1) * r := by
  obtain ⟨k, hk⟩ := exists_nat_ge (M / r)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (div_le_iff₀ hr).1 (hk.trans ((Nat.cast_le.mpr hn).trans (by linarith)))

theorem tendsto_scatteringTrialBernsteinGradient {R : ℝ} (hR : 0 < R) (g : C(I, ℝ)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) R) :
    Tendsto (fun k ↦ scatteringTrialBernsteinGradient R g k r) atTop
      (𝓝 (g (scaledRadialCoordinate R hR r (Ioo_subset_Icc_self hr)))) := by
  let x := scaledRadialCoordinate R hR r (Ioo_subset_Icc_self hr)
  have hEval : Tendsto (fun k ↦ bernsteinApproximation k g x) atTop (𝓝 (g x)) :=
    (continuous_eval_const x : Continuous (fun f : C(I, ℝ) ↦ f x)).continuousAt.tendsto.comp
      (bernsteinApproximation_uniform g)
  refine hEval.congr' ?_
  filter_upwards [eventually_mul_add_one_ge hr.1 2, eventually_mul_add_one_ge (sub_pos.2 hr.2) 1]
    with k hk₁ hk₂
  rw [scatteringTrialBernsteinGradient, Real.smoothTransition.one_of_one_le (by linarith only [hk₁]),
    Real.smoothTransition.one_of_one_le hk₂, one_mul, one_mul]
  exact (radialBernsteinPolynomial_eq R g k hR (Ioo_subset_Icc_self hr)).symm

end
end BoseEinstein

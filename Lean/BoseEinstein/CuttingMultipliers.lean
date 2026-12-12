import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The sine and cosine cutting multipliers

The split preserves norm and the squared derivatives add with the
precise kinetic-energy error. The many-label splitting weights form
a probability distribution at each configuration.
-/

namespace BoseEinstein

open scoped RealInnerProductSpace

noncomputable section

/-- The one-body split into sine and cosine components is norm preserving. -/
theorem cutting_sin_cos_norm_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (θ : ℝ) (u : H) :
    ‖Real.sin θ • u‖ ^ 2 + ‖Real.cos θ • u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination ‖u‖ ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The squared derivative norms add with the correction from the angle derivative. -/
theorem cutting_sin_cos_derivative_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ d : ℝ) (u v : H) :
    ‖Real.sin θ • u + (Real.cos θ * d) • v‖ ^ 2 +
      ‖Real.cos θ • u - (Real.sin θ * d) • v‖ ^ 2 = ‖u‖ ^ 2 + d ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖u‖ ^ 2 + d ^ 2 * ‖v‖ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The derivative of each one-body cutoff and their combined kinetic norm. -/
theorem cutting_sin_cos_hasDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ : ℝ → ℝ} {f : ℝ → H} {u d : ℝ} {f' : H}
    (hθ : HasDerivAt θ d u) (hf : HasDerivAt f f' u) :
    let g₁ := Real.sin (θ u) • f' + (Real.cos (θ u) * d) • f u
    let g₂ := Real.cos (θ u) • f' - (Real.sin (θ u) * d) • f u
    HasDerivAt (fun x ↦ Real.sin (θ x) • f x) g₁ u ∧
      HasDerivAt (fun x ↦ Real.cos (θ x) • f x) g₂ u ∧
      ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 = ‖f'‖ ^ 2 + d ^ 2 * ‖f u‖ ^ 2 := by
  refine ⟨?_, ?_, cutting_sin_cos_derivative_norm_sq (θ u) d f' (f u)⟩
  · change HasDerivAt ((fun x ↦ Real.sin (θ x)) • f) _ u
    simpa only [mul_comm d, add_comm] using hθ.sin.smul hf
  · change HasDerivAt ((fun x ↦ Real.cos (θ x)) • f) _ u
    simpa only [neg_mul, neg_smul, sub_eq_add_neg, mul_comm d, add_comm] using hθ.cos.smul hf

/-- Probability of one assignment of labels to the two outputs of a cutoff. -/
def cuttingLabelProbability {ι : Type*} [Fintype ι] (p : ι → ℝ) (s : ι → Bool) : ℝ :=
  ∏ i, if s i then p i else 1 - p i

theorem cuttingLabelProbability_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (s : ι → Bool) :
    0 ≤ cuttingLabelProbability p s :=
  Finset.prod_nonneg (fun i _ ↦ by split <;> first | exact hp₀ i | exact sub_nonneg.mpr (hp₁ i))

theorem sum_cuttingLabelProbability {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (∑ s : ι → Bool, cuttingLabelProbability p s) = 1 := by
  let F (i : ι) (b : Bool) := if b then p i else 1 - p i
  calc
    _ = ∑ s : ι → Bool, ∏ i, F i (s i) := rfl
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = _ := by simp [F]


/-- A specified label is retained with its one-body probability. -/
theorem sum_cuttingLabelProbability_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i : ι) :
    (∑ s : ι → Bool, if s i then cuttingLabelProbability p s else 0) = p i := by
  let F (j : ι) (b : Bool) := if j = i ∧ b = false then 0 else if b then p j else 1 - p j
  have h (s : ι → Bool) : (∏ j, F j (s j)) = if s i then cuttingLabelProbability p s else 0 := by
    cases hs : s i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F, hs])
    | true =>
      simp only [ite_true, cuttingLabelProbability]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [F, hj, hs]
  calc
    _ = ∑ s : ι → Bool, ∏ j, F j (s j) := Finset.sum_congr rfl (fun s _ ↦ (h s).symm)
    _ = ∏ j, ∑ b, F j b := (Fintype.prod_sum F).symm
    _ = ∏ j, if j = i then p i else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [F, hj]
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        rw [ite_eq_right hj]
      · simp

theorem cuttingLabelProbability_mean_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    (∑ s : ι → Bool, cuttingLabelProbability p s * ∑ i, if s i then (1 : ℝ) else 0) =
      ∑ i, p i := by
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [sum_cuttingLabelProbability_fixed]

/-- Discarding the interactions across the two outputs cannot increase
the potential energy averaged over the assignments. -/
theorem cuttingLabelProbability_pairEnergy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (v : ι → ι → ℝ) (hv : ∀ i j, 0 ≤ v i j) :
    (∑ s : ι → Bool, cuttingLabelProbability p s * ∑ i, ∑ j, if s i = s j then v i j else 0) ≤
      ∑ i, ∑ j, v i j := by
  calc
    _ ≤ ∑ s : ι → Bool, cuttingLabelProbability p s * ∑ i, ∑ j, v i j := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (cuttingLabelProbability_nonneg p hp₀ hp₁ s)
      exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ by
        split <;> first | exact le_rfl | exact hv i j))
    _ = _ := by rw [← Finset.sum_mul, sum_cuttingLabelProbability, one_mul]

end
end BoseEinstein

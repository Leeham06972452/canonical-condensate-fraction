import BoseEinstein.CuttingMultipliers

/-!
# Kinetic energy after splitting the labels

For one derivative direction all other factors only supply their
independent squared splitting weights. Summing the two derivatives at
the active label gives the one-body cutoff correction.
-/

namespace BoseEinstein

open scoped RealInnerProductSpace

noncomputable section

/-- The real sine or cosine multiplier at one assigned label. -/
def cuttingBranchFactor (θ : ℝ) (s : Bool) : ℝ :=
  if s then Real.sin θ else Real.cos θ

/-- Derivative of the selected component at the active label. -/
def cuttingBranchDerivative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ d : ℝ) (ψ ψ' : H) (s : Bool) : H :=
  if s then Real.sin θ • ψ' + (Real.cos θ * d) • ψ
  else Real.cos θ • ψ' - (Real.sin θ * d) • ψ

/-- Summing over all label assignments adds only the derivative of the
angle at the active label to the original squared derivative. -/
theorem sum_cuttingBranchDerivative_norm_sq {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ι → ℝ) (i : ι) (d : ℝ) (ψ ψ' : H) :
    (∑ s : ι → Bool, ‖(∏ j ∈ Finset.univ.erase i, cuttingBranchFactor (θ j) (s j)) •
      cuttingBranchDerivative (θ i) d ψ ψ' (s i)‖ ^ 2) =
      ‖ψ'‖ ^ 2 + d ^ 2 * ‖ψ‖ ^ 2 := by
  let F (j : ι) (s : Bool) :=
    if j = i then ‖cuttingBranchDerivative (θ i) d ψ ψ' s‖ ^ 2 else cuttingBranchFactor (θ j) s ^ 2
  have hR (s : ι → Bool) :
      ‖(∏ j ∈ Finset.univ.erase i, cuttingBranchFactor (θ j) (s j)) •
        cuttingBranchDerivative (θ i) d ψ ψ' (s i)‖ ^ 2 = ∏ j, F j (s j) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.prod_pow,
      ← Finset.prod_erase_mul _ _ (a := i) (Finset.mem_univ i)]
    have h (j : ι) (hj : j ∈ Finset.univ.erase i) :
        F j (s j) = cuttingBranchFactor (θ j) (s j) ^ 2 := ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [Finset.prod_congr rfl h, show F i (s i) = _ from ite_eq_left rfl]
  have hRow (j : ι) : (∑ s : Bool, F j s) =
      if j = i then ‖ψ'‖ ^ 2 + d ^ 2 * ‖ψ‖ ^ 2 else 1 := by
    by_cases h : j = i
    · simp only [F, ite_eq_left h, Fintype.sum_bool, cuttingBranchDerivative, Bool.false_eq_true,
        ite_false, ite_true]
      exact cutting_sin_cos_derivative_norm_sq _ _ _ _
    · simp only [F, ite_eq_right h, Fintype.sum_bool, cuttingBranchFactor, Bool.false_eq_true, ite_false,
        ite_true]
      exact Real.sin_sq_add_cos_sq _
  calc
    _ = ∑ s : ι → Bool, ∏ j, F j (s j) := Finset.sum_congr rfl (fun s _ ↦ hR s)
    _ = ∏ j, ∑ s, F j s := (Fintype.prod_sum F).symm
    _ = _ := by
      simp_rw [hRow]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        rw [ite_eq_right hj]
      · simp

end
end BoseEinstein

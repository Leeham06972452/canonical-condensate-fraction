import BoseEinstein.LocalExchangeScreeningLoss

/-!
# Exact kinetic identity for the two-output screen

The product of the two-component label vectors is unit length. Its
derivative is orthogonal to that vector, and the derivative terms for
distinct labels are mutually orthogonal.
-/

namespace BoseEinstein

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private def screenComponent (θ : α → ℝ) (a : α) (b : Bool) : ℝ :=
  if b then Real.sin (θ a) else Real.cos (θ a)

private def screenComponentDerivative (θ dθ : α → ℝ) (a : α) (b : Bool) : ℝ :=
  if b then Real.cos (θ a) * dθ a else -(Real.sin (θ a) * dθ a)

private def screenDifferentiateOne (θ dθ : α → ℝ) (i a : α) (b : Bool) : ℝ :=
  if a = i then screenComponentDerivative θ dθ a b else screenComponent θ a b

private def screenOneLabelDerivative (θ dθ : α → ℝ) (i : α) (s : α → Bool) : ℝ :=
  ∏ a, screenDifferentiateOne θ dθ i a (s a)

private theorem sum_screenProduct_overlap (f g : α → Bool → ℝ) :
    (∑ s : α → Bool, (∏ a, f a (s a)) * (∏ a, g a (s a))) =
      ∏ a, ∑ b : Bool, f a b * g a b := by
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a b ↦ f a b * g a b)).symm

omit [Fintype α] [DecidableEq α] in
private theorem sum_screenComponent_mul_derivative (θ dθ : α → ℝ) (a : α) :
    (∑ b : Bool, screenComponent θ a b * screenComponentDerivative θ dθ a b) = 0 := by
  simp only [Fintype.sum_bool, screenComponent, screenComponentDerivative, Bool.false_eq_true,
    ite_false, ite_true]
  ring

omit [Fintype α] [DecidableEq α] in
private theorem sum_screenComponent_sq (θ : α → ℝ) (a : α) :
    (∑ b : Bool, screenComponent θ a b * screenComponent θ a b) = 1 := by
  simp only [Fintype.sum_bool, screenComponent, Bool.false_eq_true, ite_false, ite_true]
  nlinarith only [Real.sin_sq_add_cos_sq (θ a)]

omit [Fintype α] [DecidableEq α] in
private theorem sum_screenComponentDerivative_sq (θ dθ : α → ℝ) (a : α) :
    (∑ b : Bool, screenComponentDerivative θ dθ a b * screenComponentDerivative θ dθ a b) = dθ a ^ 2 := by
  simp only [Fintype.sum_bool, screenComponentDerivative, Bool.false_eq_true, ite_false, ite_true]
  linear_combination (dθ a ^ 2) * Real.sin_sq_add_cos_sq (θ a)

private theorem sum_screenAssignment_overlap (θ dθ : α → ℝ) (i : α) :
    (∑ s : α → Bool, exchangeScreenAssignmentAmplitude θ s * screenOneLabelDerivative θ dθ i s) = 0 := by
  change (∑ s : α → Bool, (∏ a, screenComponent θ a (s a)) *
    (∏ a, screenDifferentiateOne θ dθ i a (s a))) = 0
  rw [sum_screenProduct_overlap]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [screenDifferentiateOne] using sum_screenComponent_mul_derivative θ dθ i

private theorem sum_screenDerivative_overlap (θ dθ : α → ℝ) (i j : α) :
    (∑ s : α → Bool, screenOneLabelDerivative θ dθ i s * screenOneLabelDerivative θ dθ j s) =
      if i = j then dθ i ^ 2 else 0 := by
  unfold screenOneLabelDerivative
  rw [sum_screenProduct_overlap]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simpa [screenDifferentiateOne] using sum_screenComponentDerivative_sq θ dθ i
    · intro a _ ha
      simpa only [screenDifferentiateOne, ite_eq_right ha] using sum_screenComponent_sq θ a
    · simp
  · rw [ite_eq_right hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [screenDifferentiateOne, hij, mul_comm] using
      sum_screenComponent_mul_derivative θ dθ i

private theorem hasDerivAt_exchangeScreenAssignmentAmplitude (θ : α → ℝ → ℝ) (dθ : α → ℝ)
    (t : ℝ) (hθ : ∀ a, HasDerivAt (θ a) (dθ a) t) (s : α → Bool) :
    HasDerivAt (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s)
      (∑ i, screenOneLabelDerivative (fun a ↦ θ a t) dθ i s) t := by
  have h (i : α) (_ : i ∈ Finset.univ) : HasDerivAt
      (fun x ↦ screenComponent (fun a ↦ θ a x) i (s i))
      (screenComponentDerivative (fun a ↦ θ a t) dθ i (s i)) t := by
    cases he : s i
    · simpa only [screenComponent, screenComponentDerivative, he, Bool.false_eq_true,
        ite_false, neg_mul] using (hθ i).cos
    · simpa only [screenComponent, screenComponentDerivative, he, ite_true] using (hθ i).sin
  have hp := HasDerivAt.fun_finsetProd h
  change HasDerivAt (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) _ t at hp
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i hi
  let F (j : α) := screenDifferentiateOne (fun a ↦ θ a t) dθ i j (s j)
  change (∏ j, F j) = _
  rw [← Finset.prod_erase_mul _ F hi, smul_eq_mul]
  have hRest : (∏ j ∈ Finset.univ.erase i, F j) =
      ∏ j ∈ Finset.univ.erase i, screenComponent (fun a ↦ θ a t) j (s j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [F, screenDifferentiateOne, Finset.ne_of_mem_erase hj]
  rw [hRest]
  simp [F, screenDifferentiateOne]

/-- The routed amplitudes have exact angular kinetic cost. The inner
product of the amplitudes with their derivatives is zero. -/
theorem exchangeScreenAssignmentAmplitude_derivative_identities (θ : α → ℝ → ℝ) (dθ : α → ℝ)
    (t : ℝ) (hθ : ∀ a, HasDerivAt (θ a) (dθ a) t) :
    (∑ s : α → Bool, deriv (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) t ^ 2) =
        ∑ i, dθ i ^ 2 ∧
      (∑ s : α → Bool, exchangeScreenAssignmentAmplitude (fun a ↦ θ a t) s *
        deriv (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) t) = 0 := by
  let angle (a : α) := θ a t
  let B := screenOneLabelDerivative angle dθ
  have hDer (s : α → Bool) :
      deriv (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) t = ∑ i, B i s :=
    (hasDerivAt_exchangeScreenAssignmentAmplitude θ dθ t hθ s).deriv
  simp only [hDer]
  constructor
  · calc
      _ = ∑ i, ∑ j, ∑ s : α → Bool, B i s * B j s := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_congr rfl (fun s _ ↦ mul_comm _ _)
      _ = _ := by simp [B, sum_screenDerivative_overlap]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [B, angle, sum_screenAssignment_overlap]

/-- The sum of squared wave derivatives after screening is the input
kinetic density plus the exact angular cost times the input density. -/
theorem sum_deriv_exchangeScreenRoutedWave_norm_sq (θ : α → ℝ → ℝ) (dθ : α → ℝ)
    (ψ : ℝ → ℂ) (t : ℝ) (dψ : ℂ) (hψ : HasDerivAt ψ dψ t)
    (hθ : ∀ a, HasDerivAt (θ a) (dθ a) t) :
    (∑ s : α → Bool, ‖deriv (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s • ψ x) t‖ ^ 2) =
      ‖dψ‖ ^ 2 + (∑ a, dθ a ^ 2) * ‖ψ t‖ ^ 2 := by
  let A (s : α → Bool) := exchangeScreenAssignmentAmplitude (fun a ↦ θ a t) s
  let D (s : α → Bool) := deriv (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) t
  have h (s : α → Bool) : HasDerivAt
      (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s • ψ x)
      (D s • ψ t + A s • dψ) t := by
    have h := hasDerivAt_exchangeScreenAssignmentAmplitude θ dθ t hθ s
    simpa only [add_comm] using (h.deriv.symm ▸ h).smul hψ
  obtain ⟨hD, hAD⟩ := exchangeScreenAssignmentAmplitude_derivative_identities θ dθ t hθ
  change (∑ s, D s ^ 2) = _ at hD
  change (∑ s, A s * D s) = 0 at hAD
  have hA : (∑ s, A s ^ 2) = 1 := sum_exchangeScreenAssignmentAmplitude_sq _
  simp only [(h _).deriv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  have hCross (s : α → Bool) :
      2 * (A s * (D s * ⟪ψ t, dψ⟫)) = (A s * D s) * (2 * ⟪ψ t, dψ⟫) := by ring
  simp only [hCross, Finset.sum_add_distrib, ← Finset.sum_mul, hA, hD, hAD, zero_mul, one_mul, add_zero]
  ring

end
end BoseEinstein

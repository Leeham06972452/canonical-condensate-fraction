import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Species rotation and local occupation observables

At fixed labelled positions, the second-quantized exchange acts on the
species amplitudes by a product of two-dimensional rotations. The
identities here allow superpositions of species assignments and preserve
all joint position observables on regions where the rotation is complete.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- The one-label rotation coefficient, with the output species first.
The physical species is `false` and the auxiliary species is `true`. -/
def localExchangeCoefficient (θ : ℝ) (output input : Bool) : ℝ :=
  match output, input with
  | false, false => Real.cos θ
  | false, true => Real.sin θ
  | true, false => -Real.sin θ
  | true, true => Real.cos θ

private theorem sum_localExchangeCoefficient_mul (θ : ℝ) (a b : Bool) :
    (∑ r : Bool, localExchangeCoefficient θ r a * localExchangeCoefficient θ r b) =
      if a = b then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq θ
  cases a <;> cases b <;> simp [localExchangeCoefficient] <;> nlinarith

/-- Product of the local rotation coefficients at fixed positions. -/
def localExchangeTensor {ι : Type*} [Fintype ι] (θ : ι → ℝ) (r s : ι → Bool) : ℂ :=
  ∏ i, (localExchangeCoefficient (θ i) (r i) (s i) : ℂ)

/-- The rotation of all species amplitudes at a fixed spatial configuration. -/
def localExchangeAmplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ) (r : ι → Bool) : ℂ :=
  ∑ s, localExchangeTensor θ r s * ψ s

@[simp] private theorem star_localExchangeTensor {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (r s : ι → Bool) :
    star (localExchangeTensor θ r s) = localExchangeTensor θ r s := by
  simp [localExchangeTensor]

private theorem sum_localExchangeTensor_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (s t : ι → Bool) :
    (∑ r, localExchangeTensor θ r s * localExchangeTensor θ r t) =
      if s = t then 1 else 0 := by
  simp only [localExchangeTensor, ← Finset.prod_mul_distrib, ← Complex.ofReal_mul]
  let f (i : ι) (r : Bool) : ℂ :=
    ↑(localExchangeCoefficient (θ i) r (s i) * localExchangeCoefficient (θ i) r (t i))
  change ∑ r : ι → Bool, ∏ i, f i (r i) = _
  rw [← Fintype.prod_sum f]
  unfold f
  simp only [← Complex.ofReal_sum, sum_localExchangeCoefficient_mul]
  by_cases h : s = t
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by simpa [funext_iff] using h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem localExchangeTensor_neg {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (r s : ι → Bool) :
    localExchangeTensor (fun i ↦ -θ i) r s = localExchangeTensor θ s r := by
  unfold localExchangeTensor
  apply Finset.prod_congr rfl
  intro i _
  cases r i <;> cases s i <;> simp [localExchangeCoefficient]

/-- Rotating by the opposite angle recovers every input amplitude. -/
theorem localExchangeAmplitude_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ) (s : ι → Bool) :
    localExchangeAmplitude (fun i ↦ -θ i) (localExchangeAmplitude θ ψ) s = ψ s := by
  simp only [localExchangeAmplitude, localExchangeTensor_neg, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_localExchangeTensor_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- The pointwise species exchange preserves the pairing of complex
amplitudes, including configurations where the assignment is coherent. -/
theorem sum_localExchangeAmplitude_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ χ : (ι → Bool) → ℂ) :
    (∑ r, localExchangeAmplitude θ ψ r * star (localExchangeAmplitude θ χ r)) =
      ∑ s, ψ s * star (χ s) := by
  calc
    _ = ∑ r, ∑ s, ∑ t,
        (localExchangeTensor θ r s * localExchangeTensor θ r t) * (ψ s * star (χ t)) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [localExchangeAmplitude, star_sum, star_mul, star_localExchangeTensor]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ s, ∑ t, ∑ r,
        (localExchangeTensor θ r s * localExchangeTensor θ r t) * (ψ s * star (χ t)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [← Finset.sum_mul, sum_localExchangeTensor_mul]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · simp

/-- Rotating by `π/2` forces the output species to be the opposite of
the input species for every nonzero rotation coefficient. -/
theorem localExchangeTensor_eq_zero_of_plateau {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (r s : ι → Bool) (i : ι) (hi : θ i = Real.pi / 2) (hrs : r i = s i) :
    localExchangeTensor θ r s = 0 := by
  classical
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi, hrs]
  cases s i <;> simp [localExchangeCoefficient, Real.cos_pi_div_two]

/-- Rotation by zero cannot change the species at the label. -/
theorem localExchangeTensor_eq_zero_of_fixed {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (r s : ι → Bool) (i : ι) (hi : θ i = 0) (hrs : r i ≠ s i) :
    localExchangeTensor θ r s = 0 := by
  classical
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi]
  revert hrs
  cases r i <;> cases s i <;> simp [localExchangeCoefficient]

/-- At forbidden output positions a same-species input pair is already
absent. A surviving mixed input pair must see the same deterministic
rotation at both positions. These conditions force the rotated amplitude
of a same-species output pair to vanish. -/
theorem localExchangeAmplitude_eq_zero_of_screened_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ) (r : ι → Bool) (i j : ι) (hr : r i = r j)
    (hSame : ∀ s, s i = s j → ψ s = 0)
    (hMixed : ∀ s, s i ≠ s j → ψ s ≠ 0 →
      (θ i = 0 ∧ θ j = 0) ∨ (θ i = Real.pi / 2 ∧ θ j = Real.pi / 2)) :
    localExchangeAmplitude θ ψ r = 0 := by
  unfold localExchangeAmplitude
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : ψ s = 0
  · simp [hs]
  have hn : s i ≠ s j := fun h ↦ hs (hSame s h)
  have hTensor : localExchangeTensor θ r s = 0 := by
    by_contra hT
    rcases hMixed s hn hs with h0 | hπ
    · have hi : r i = s i := by
        by_contra h
        exact hT (localExchangeTensor_eq_zero_of_fixed θ r s i h0.1 h)
      have hj : r j = s j := by
        by_contra h
        exact hT (localExchangeTensor_eq_zero_of_fixed θ r s j h0.2 h)
      exact hn (hi.symm.trans (hr.trans hj))
    · have hi : r i ≠ s i := fun h ↦ hT (localExchangeTensor_eq_zero_of_plateau θ r s i hπ.1 h)
      have hj : r j ≠ s j := fun h ↦ hT (localExchangeTensor_eq_zero_of_plateau θ r s j hπ.2 h)
      rw [← hr] at hj
      revert hi hj hn
      cases r i <;> cases s i <;> cases s j <;> decide
  simp [hTensor]

/-- A diagonal observable has the same expectation before and after
the rotation if its two evaluations agree on every nonzero coefficient.
This is an identity for arbitrary complex input amplitudes. -/
theorem sum_localExchangeAmplitude_weighted_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ) (fin fout : (ι → Bool) → ℝ)
    (h : ∀ r s, localExchangeTensor θ r s ≠ 0 → fout r = fin s) :
    (∑ r, fout r * ‖localExchangeAmplitude θ ψ r‖ ^ 2) = ∑ s, fin s * ‖ψ s‖ ^ 2 := by
  have hMap (r : ι → Bool) :
      localExchangeAmplitude θ (fun s ↦ (fin s : ℂ) * ψ s) r =
        (fout r : ℂ) * localExchangeAmplitude θ ψ r := by
    simp only [localExchangeAmplitude, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : localExchangeTensor θ r s = 0
    · simp [hs]
    · rw [h r s hs]
      ring
  have hPair := sum_localExchangeAmplitude_mul_star θ (fun s ↦ (fin s : ℂ) * ψ s) ψ
  have hNorm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  simp_rw [hMap, mul_assoc, hNorm] at hPair
  exact_mod_cast hPair

/-- On every collection of positions in a full-exchange plateau, the
joint law of the auxiliary indicators is the input physical indicator
law. A function of the joint indicators may test counts on any subcells. -/
theorem sum_localExchangeAmplitude_plateau_observable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ) (S : Set ι) (hθ : ∀ i ∈ S, θ i = Real.pi / 2)
    (F : (S → Bool) → ℝ) :
    (∑ r, F (fun i ↦ r i) * ‖localExchangeAmplitude θ ψ r‖ ^ 2) =
      ∑ s, F (fun i ↦ !(s i)) * ‖ψ s‖ ^ 2 := by
  apply sum_localExchangeAmplitude_weighted_norm_sq
  intro r s hrs
  congr 1
  funext i
  have hn : r i ≠ s i := fun h ↦ hrs (localExchangeTensor_eq_zero_of_plateau θ r s i
    (hθ i i.property) h)
  revert hn
  cases r i <;> cases s i <;> decide

end
end BoseEinstein

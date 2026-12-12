import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Smooth proximity screening for local particle exchange

For one auxiliary label, each proximity test has an amplitude in `[0, 1]`.
The product of the complementary squared amplitudes gives a smooth angle.
The gradient bound is linear in the number of nearby pairs and has a
constant independent of the number of targets.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- The screening angle is zero when all tests vanish and is `π / 2` when
any test is fully active. -/
def exchangeScreenAngle {ι : Type*} (s : Finset ι) (q : ι → ℝ) : ℝ :=
  (Real.pi / 2) * (1 - ∏ i ∈ s, (1 - q i ^ 2))

/-- One fully active pair test removes the corresponding auxiliary label
from the retained species. -/
theorem exchangeScreenAngle_cos_eq_zero {ι : Type*} {s : Finset ι} {q : ι → ℝ}
    {i : ι} (hi : i ∈ s) (hq : q i = 1) : Real.cos (exchangeScreenAngle s q) = 0 := by
  rw [exchangeScreenAngle, Finset.prod_eq_zero hi (by simp [hq]), sub_zero, mul_one,
    Real.cos_pi_div_two]

theorem exchangeScreenAngle_eq_zero {ι : Type*} {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ s, q i = 0) : exchangeScreenAngle s q = 0 := by
  rw [exchangeScreenAngle, Finset.prod_eq_one (fun i hi ↦ by simp [hq i hi]), sub_self, mul_zero]

/-- The angle stays between the untouched and fully discarded values. -/
theorem exchangeScreenAngle_mem_Icc {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ q i) (h₁ : ∀ i ∈ s, q i ≤ 1) :
    exchangeScreenAngle s q ∈ Set.Icc 0 (Real.pi / 2) := by
  have h (i) (hi : i ∈ s) : 0 ≤ 1 - q i ^ 2 := sub_nonneg.mpr (pow_le_one₀ (h₀ i hi) (h₁ i hi))
  have hp₀ := Finset.prod_nonneg h
  have hp₁ := Finset.prod_le_one₀ h (fun i _ ↦ sub_le_self _ (sq_nonneg (q i)))
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  exact ⟨mul_nonneg hπ (sub_nonneg.mpr hp₁), mul_le_of_le_one_right hπ (sub_le_self _ hp₀)⟩

/-- Relabeling the targets leaves the product angle invariant. -/
theorem exchangeScreenAngle_map {ι κ : Type*} (e : ι ↪ κ) (s : Finset ι) (q : κ → ℝ) :
    exchangeScreenAngle (s.map e) q = exchangeScreenAngle s (q ∘ e) := by
  simp [exchangeScreenAngle]

theorem exchangeScreenAngle_contDiff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) (q : ι → E → ℝ) (hq : ∀ i ∈ s, ContDiff ℝ n (q i)) :
    ContDiff ℝ n (fun x ↦ exchangeScreenAngle s (fun i ↦ q i x)) := by
  unfold exchangeScreenAngle
  exact contDiff_const.mul (contDiff_const.sub (contDiff_prod fun i hi ↦
    contDiff_const.sub ((hq i hi).pow 2)))

/-- At most one unit of probability comes from the mutually exclusive
events in which exactly one test is active. -/
private theorem sum_single_test_weights_le_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ w i) (h₁ : ∀ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * ∏ j ∈ s.erase i, (1 - w j)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h₀i := h₀ i (Finset.mem_insert_self _ _)
    have h₁i := h₁ i (Finset.mem_insert_self _ _)
    have h₀s (j) (hj : j ∈ s) := h₀ j (Finset.mem_insert_of_mem hj)
    have h₁s (j) (hj : j ∈ s) := h₁ j (Finset.mem_insert_of_mem hj)
    have hp : (∏ j ∈ s, (1 - w j)) ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ sub_nonneg.mpr (h₁s j hj)) (fun j hj ↦ sub_le_self _ (h₀s j hj))
    rw [Finset.sum_insert hi, Finset.erase_insert hi]
    have hrest : (∑ j ∈ s, w j * ∏ k ∈ (insert i s).erase j, (1 - w k)) =
        (1 - w i) * ∑ j ∈ s, w j * ∏ k ∈ s.erase j, (1 - w k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [Finset.erase_insert_of_ne hij, Finset.prod_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]
    calc
      _ ≤ w i * 1 + (1 - w i) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hp h₀i) (mul_le_mul_of_nonneg_left (ih h₀s h₁s) (sub_nonneg.mpr h₁i))
      _ = _ := by ring

private def exchangeScreenWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ)
    (i : ι) : ℝ := q i * ∏ j ∈ s.erase i, (1 - q j ^ 2)

private theorem sum_exchangeScreenWeight_sq_le_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ q i) (h₁ : ∀ i ∈ s, q i ≤ 1) :
    (∑ i ∈ s, exchangeScreenWeight s q i ^ 2) ≤ 1 := by
  have hw (i) (hi : i ∈ s) : q i ^ 2 ≤ 1 := pow_le_one₀ (h₀ i hi) (h₁ i hi)
  refine (Finset.sum_le_sum (fun i hi ↦ ?_)).trans
    (sum_single_test_weights_le_one s (fun i ↦ q i ^ 2) (fun i _ ↦ sq_nonneg _) hw)
  have hP₀ : 0 ≤ ∏ j ∈ s.erase i, (1 - q j ^ 2) :=
    Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hw j (Finset.mem_of_mem_erase hj))
  have hP₁ : (∏ j ∈ s.erase i, (1 - q j ^ 2)) ≤ 1 := Finset.prod_le_one₀
    (fun j hj ↦ sub_nonneg.mpr (hw j (Finset.mem_of_mem_erase hj))) (fun j _ ↦ sub_le_self _ (sq_nonneg _))
  rw [exchangeScreenWeight, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hP₀ (sub_nonneg.mpr hP₁)]) (sq_nonneg _)

/-- In any Cartesian direction, the screened angular derivative is bounded
by the sum of the squared pair-test derivatives. -/
theorem exchangeScreenAngle_deriv_sq_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℝ → ℝ) (dq : ι → ℝ) (t : ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ q i t) (h₁ : ∀ i ∈ s, q i t ≤ 1)
    (hd : ∀ i ∈ s, HasDerivAt (q i) (dq i) t) :
    deriv (fun z ↦ exchangeScreenAngle s (fun i ↦ q i z)) t ^ 2 ≤
      Real.pi ^ 2 * ∑ i ∈ s, dq i ^ 2 := by
  let w := exchangeScreenWeight s (fun i ↦ q i t)
  have hEq : HasDerivAt (fun z ↦ exchangeScreenAngle s (fun i ↦ q i z))
      (Real.pi * ∑ i ∈ s, w i * dq i) t := by
    have hTest (i) (hi : i ∈ s) : HasDerivAt (fun z ↦ 1 - q i z ^ 2)
        (-(2 * q i t * dq i)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hd i hi).pow 2) using 1
      ring
    have hp := (hasDerivAt_const t (1 : ℝ)).sub (HasDerivAt.fun_finsetProd hTest)
    have h := hp.const_mul (Real.pi / 2)
    change HasDerivAt (fun z ↦ exchangeScreenAngle s (fun i ↦ q i z)) _ t at h
    convert h using 1
    simp only [w, exchangeScreenWeight, zero_sub, ← Finset.sum_neg_distrib, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hEq.deriv, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, dq i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s w dq
    _ ≤ 1 * ∑ i ∈ s, dq i ^ 2 := mul_le_mul_of_nonneg_right
      (sum_exchangeScreenWeight_sq_le_one s _ h₀ h₁) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := one_mul _

/-- The probability of discarding the auxiliary label is bounded by the
number of tests whose collision neighborhoods contain the pair. -/
theorem exchangeScreenAngle_loss_le {ι : Type*} (s : Finset ι) (q : ι → ℝ) (active : ι → Prop)
    [DecidablePred active] (h : ∀ i ∈ s, ¬ active i → q i = 0) :
    Real.sin (exchangeScreenAngle s q) ^ 2 ≤ ∑ i ∈ s, if active i then (1 : ℝ) else 0 := by
  by_cases hs : ∃ i ∈ s, active i
  · obtain ⟨i, hi, ha⟩ := hs
    calc
      _ ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (exchangeScreenAngle s q), sq_nonneg (Real.cos (exchangeScreenAngle s q))]
      _ = (if active i then (1 : ℝ) else 0) := by simp [ha]
      _ ≤ _ := Finset.single_le_sum (f := fun j ↦ if active j then (1 : ℝ) else 0)
        (fun j _ ↦ by split <;> norm_num) hi
  · rw [exchangeScreenAngle_eq_zero (fun i hi ↦ h i hi (fun ha ↦ hs ⟨i, hi, ha⟩)), Real.sin_zero,
      zero_pow (by decide)]
    exact Finset.sum_nonneg fun j _ ↦ by split <;> norm_num

/-- Ordered incidences of auxiliary labels with their nearby targets.
Taking the target type to be a sum combines the physical targets with
the other auxiliary targets. -/
def exchangeScreenCollisionCount {α β : Type*} [Fintype α] (s : α → Finset β)
    (near : α → β → Prop) [∀ a, DecidablePred (near a)] : ℝ :=
  ∑ a, ∑ b ∈ s a, if near a b then 1 else 0

/-- The expected discarded number conditional on a configuration is
bounded by its number of close pair incidences. -/
theorem sum_exchangeScreenAngle_loss_le {α β : Type*} [Fintype α] (s : α → Finset β)
    (q : α → β → ℝ) (near : α → β → Prop) [∀ a, DecidablePred (near a)]
    (hq : ∀ a b, b ∈ s a → ¬ near a b → q a b = 0) :
    (∑ a, Real.sin (exchangeScreenAngle (s a) (q a)) ^ 2) ≤
      exchangeScreenCollisionCount s near :=
  Finset.sum_le_sum (fun a _ ↦ exchangeScreenAngle_loss_le (s a) (q a) (near a) (hq a))

/-- Summing over all particle and Cartesian directions charges each pair
only through the squared gradient of its own proximity test. In
particular the bound has no factor that grows with the number of labels. -/
theorem sum_exchangeScreenAngle_deriv_sq_le_collisionCount {α β κ : Type*}
    [Fintype α] [DecidableEq β] [Fintype κ] (s : α → Finset β)
    (q : α → β → κ → ℝ → ℝ) (dq : α → β → κ → ℝ) (t : κ → ℝ)
    (near : α → β → Prop) [∀ a, DecidablePred (near a)] (M : ℝ)
    (h₀ : ∀ a b k, b ∈ s a → 0 ≤ q a b k (t k))
    (h₁ : ∀ a b k, b ∈ s a → q a b k (t k) ≤ 1)
    (hd : ∀ a b k, b ∈ s a → HasDerivAt (q a b k) (dq a b k) (t k))
    (hlocal : ∀ a b, b ∈ s a → (∑ k, dq a b k ^ 2) ≤ if near a b then M else 0) :
    (∑ a, ∑ k, deriv (fun z ↦ exchangeScreenAngle (s a) (fun b ↦ q a b k z)) (t k) ^ 2) ≤
      Real.pi ^ 2 * M * exchangeScreenCollisionCount s near := by
  calc
    _ ≤ ∑ a, ∑ k, Real.pi ^ 2 * ∑ b ∈ s a, dq a b k ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum fun k _ ↦ exchangeScreenAngle_deriv_sq_le (s a)
        (fun b ↦ q a b k) (fun b ↦ dq a b k) (t k) (fun b hb ↦ h₀ a b k hb)
          (fun b hb ↦ h₁ a b k hb) (fun b hb ↦ hd a b k hb)
    _ = Real.pi ^ 2 * ∑ a, ∑ b ∈ s a, ∑ k, dq a b k ^ 2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_comm)
    _ ≤ Real.pi ^ 2 * ∑ a, ∑ b ∈ s a, if near a b then M else 0 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (hlocal a)))
        (sq_nonneg _)
    _ = _ := by
      rw [mul_assoc]
      simp only [exchangeScreenCollisionCount, Finset.mul_sum, mul_ite, mul_one, mul_zero]

end
end BoseEinstein

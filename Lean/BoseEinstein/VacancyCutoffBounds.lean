import BoseEinstein.VacancyTraceTrial

/-!
# Weight and gradient bounds for the vacancy cutoffs

At each position at most one site changes the one-body wave. A
telescoping product bound controls the total loss of squared norms,
and the separate one-body derivative costs control the product
gradient.
-/

namespace BoseEinstein

open Set

noncomputable section

private theorem one_sub_prod_le_sum_sub {J : Type*} (S : Finset J) {c : J → ℝ}
    (hc : ∀ j ∈ S, c j ∈ Icc (0 : ℝ) 1) :
    1 - (∏ j ∈ S, c j) ≤ ∑ j ∈ S, (1 - c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hC (k : J) (hk : k ∈ S) : c k ∈ Icc (0 : ℝ) 1 := hc k (Finset.mem_insert_of_mem hk)
    have hjC := hc j (Finset.mem_insert_self _ _)
    have hProd : (∏ k ∈ S, c k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k hk ↦ (hC k hk).1) (fun k hk ↦ (hC k hk).2)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    calc
      _ = (1 - c j) + c j * (1 - ∏ k ∈ S, c k) := by ring
      _ ≤ (1 - c j) + (1 - ∏ k ∈ S, c k) :=
        add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hProd) hjC.2) _
      _ ≤ _ := add_le_add_right (ih hC) _

/-- The total surviving squared cutoff mass at a configuration is at
least the number of sites minus the number of particles. -/
theorem sum_vacancyCutoff_sq_ge {I J P : Type*} [Fintype I] [Fintype J]
    (c : I → P → ℝ) (hc : ∀ i x, c i x ∈ Icc (0 : ℝ) 1)
    (hSep : ∀ x i k, i ≠ k → c i x < 1 → c k x = 1) (X : J → P) :
    (Fintype.card I : ℝ) - (Fintype.card J : ℝ) ≤ ∑ i, (∏ j, c i (X j)) ^ 2 := by
  classical
  have hSite (x : P) : (∑ i, (1 - c i x ^ 2)) ≤ 1 := by
    by_cases h : ∃ i, c i x < 1
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · linarith [sq_nonneg (c i x)]
      · intro k _ hk
        simp only [hSep x i k hk.symm hi, one_pow, sub_self]
      · simp
    · have hC (i : I) : c i x = 1 := le_antisymm (hc i x).2 (le_of_not_gt (fun hi ↦ h ⟨i, hi⟩))
      simp only [hC, one_pow, sub_self, Finset.sum_const_zero, zero_le_one]
  have hLoss (i : I) : 1 - (∏ j, c i (X j)) ^ 2 ≤ ∑ j, (1 - c i (X j) ^ 2) := by
    rw [← Finset.prod_pow]
    exact one_sub_prod_le_sum_sub Finset.univ
      (fun j _ ↦ ⟨sq_nonneg _, pow_le_one₀ (hc i (X j)).1 (hc i (X j)).2⟩)
  have h := calc
    (∑ i, (1 - (∏ j, c i (X j)) ^ 2)) ≤ ∑ i, ∑ j, (1 - c i (X j) ^ 2) :=
      Finset.sum_le_sum (fun i _ ↦ hLoss i)
    _ = ∑ j, ∑ i, (1 - c i (X j) ^ 2) := Finset.sum_comm
    _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum (fun j _ ↦ hSite (X j))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- The sum of product-gradient squares over all sites is at most
the sum of the one-body derivative costs over particle positions. -/
theorem sum_vacancyCutoffGradient_sq_le {I J P : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (c d : I → P → ℝ) (hc : ∀ i x, c i x ∈ Icc (0 : ℝ) 1)
    {C : ℝ} (hD : ∀ x, (∑ i, d i x ^ 2) ≤ C) (X : J → P) :
    (∑ i, ∑ j, (d i (X j) * ∏ k ∈ Finset.univ.erase j, c i (X k)) ^ 2) ≤ (Fintype.card J : ℝ) * C := by
  have hPoint (i : I) (j : J) : (d i (X j) * ∏ k ∈ Finset.univ.erase j, c i (X k)) ^ 2 ≤ d i (X j) ^ 2 := by
    have h₀ : 0 ≤ ∏ k ∈ Finset.univ.erase j, c i (X k) := Finset.prod_nonneg (fun k _ ↦ (hc i (X k)).1)
    have h₁ : (∏ k ∈ Finset.univ.erase j, c i (X k)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (hc i (X k)).1) (fun k _ ↦ (hc i (X k)).2)
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h₀ h₁)
  calc
    _ ≤ ∑ i, ∑ j, d i (X j) ^ 2 := Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hPoint i j))
    _ = ∑ j, ∑ i, d i (X j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : J, C := Finset.sum_le_sum (fun j _ ↦ hD (X j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end BoseEinstein

import BoseEinstein.CuttingMultipliers

/-!
# Lower tail for independent vacancies

A product of Bernoulli laws gives an exponentially small probability
for a vacancy count below a fixed fraction of its mean.
-/

namespace BoseEinstein

noncomputable section

/-- The number of successful site indicators in a single outcome. -/
def selectedSiteCount {I : Type*} [Fintype I] (s : I → Bool) : ℝ :=
  ∑ i, if s i then 1 else 0

private theorem sum_Bernoulli_exp_neg_count {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (t : ℝ) :
    (∑ s, cuttingLabelProbability p s * Real.exp (-t * selectedSiteCount s)) =
      ∏ i, (1 - p i + p i * Real.exp (-t)) := by
  let F (i : I) (b : Bool) := if b then p i * Real.exp (-t) else 1 - p i
  have h (s : I → Bool) : cuttingLabelProbability p s * Real.exp (-t * selectedSiteCount s) = ∏ i, F i (s i) := by
    unfold selectedSiteCount cuttingLabelProbability
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> simp [F]
  calc
    _ = ∑ s : I → Bool, ∏ i, F i (s i) := Finset.sum_congr rfl fun s _ ↦ h s
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = _ := by apply Finset.prod_congr rfl; intro i _; simp [F, add_comm]

/-- Exponential lower-tail bound for a finite independent vacancy count. -/
theorem independentVacancyCount_lowerTail_le {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ selectedSiteCount s ≤ q), cuttingLabelProbability p s) ≤
      Real.exp (t * q - (1 - Real.exp (-t)) * ∑ i, p i) := by
  classical
  let h := 1 - Real.exp (-t)
  have hp (s : I → Bool) : 0 ≤ cuttingLabelProbability p s := cuttingLabelProbability_nonneg p h₀ h₁ s
  have hF (i : I) : 0 ≤ 1 - p i + p i * Real.exp (-t) :=
    add_nonneg (sub_nonneg.mpr (h₁ i)) (mul_nonneg (h₀ i) (Real.exp_nonneg _))
  have hExp (i : I) : 1 - p i + p i * Real.exp (-t) ≤ Real.exp (-(h * p i)) := by
    calc
      _ = -(h * p i) + 1 := by unfold h; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hL :
      (∏ i, (1 - p i + p i * Real.exp (-t))) ≤ Real.exp (-(h * ∑ i, p i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hF i) (fun i _ ↦ hExp i)
  calc
    _ ≤ ∑ s : I → Bool, Real.exp (t * q) * (cuttingLabelProbability p s * Real.exp (-t * selectedSiteCount s)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro s _
      by_cases hq : selectedSiteCount s ≤ q
      · rw [ite_eq_left hq]
        have hs : 1 ≤ Real.exp (t * q + -t * selectedSiteCount s) :=
          Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hq ht])
        rw [mul_left_comm, ← Real.exp_add]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (hp s)
      · rw [ite_eq_right hq]
        exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hp s) (Real.exp_nonneg _))
    _ = Real.exp (t * q) * ∏ i, (1 - p i + p i * Real.exp (-t)) := by
      rw [← Finset.mul_sum, sum_Bernoulli_exp_neg_count]
    _ ≤ Real.exp (t * q) * Real.exp (-(h * ∑ i, p i)) :=
      mul_le_mul_of_nonneg_left hL (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; rfl

/-- A count below one quarter of the mean has exponential cost at
least one quarter of the mean. -/
theorem independentVacancyCount_quarterMean_le {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ selectedSiteCount s ≤ (∑ i, p i) / 4), cuttingLabelProbability p s) ≤
      Real.exp (-(∑ i, p i) / 4) := by
  refine (independentVacancyCount_lowerTail_le p h₀ h₁ (by norm_num : (0 : ℝ) ≤ 1) _).trans ?_
  apply Real.exp_le_exp.mpr
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hm : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ ↦ h₀ i)
  nlinarith [mul_le_mul_of_nonneg_right he hm]

end
end BoseEinstein

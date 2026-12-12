import BoseEinstein.IdealAnnulusBesselTrace

/-!
# Weighted trace estimate for vacancies

The total squared norms of the cutoff trials control the effective
number of sites. A bound on the sum of their form-energy defects
gives a lower bound on the sum of the hole partition functions.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- Jensen's inequality applied to the squared norms of the cutoff trials. -/
theorem sum_trialBoltzmannWeight_ge_of_mass_energy {I : Type*} [Fintype I]
    (T : Temperature) (u e : I → ℝ) (hu : ∀ i, 0 ≤ u i) (he : ∀ i, 0 ≤ e i)
    {W E : ℝ} (hW : 0 < W) (hU : W ≤ ∑ i, u i) (hE : (∑ i, e i) ≤ E) :
    W * Real.exp (-(E / W) / T.val) ≤ ∑ i, trialBoltzmannWeight T (u i) (e i) := by
  let S := ∑ i : I, u i
  let p (i : I) := u i / S
  let E₀ (i : I) := e i / u i
  have hS : 0 < S := hW.trans_le hU
  have hE₀ : 0 ≤ E := (Finset.sum_nonneg fun i _ ↦ he i).trans hE
  have hp (i : I) : 0 ≤ p i := div_nonneg (hu i) hS.le
  have hpSum : HasSum p 1 := by
    have hpEq : (∑ i, p i) = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self hS.ne'
    simpa only [hpEq] using hasSum_fintype p
  have hOne (i : I) : E₀ i * p i ≤ e i / S := by
    by_cases h : u i = 0
    · dsimp only [E₀, p]
      rw [h, div_zero, zero_mul]
      exact div_nonneg (he i) hS.le
    · dsimp only [E₀, p]
      field_simp
      exact le_rfl
  have hm : (∑ i, E₀ i * p i) ≤ E / W := by
    calc
      _ ≤ ∑ i, e i / S := Finset.sum_le_sum (fun i _ ↦ hOne i)
      _ = (∑ i, e i) / S := (Finset.sum_div ..).symm
      _ ≤ E / S := div_le_div_of_nonneg_right hE hS.le
      _ ≤ _ := div_le_div_of_nonneg_left hE₀ hW hU
  have hj := exp_neg_div_le_weighted_sum T E₀ p hp hpSum
    (hasSum_fintype (fun i ↦ E₀ i * p i)) hm (hasSum_fintype _).summable
  rw [tsum_fintype] at hj
  calc
    _ ≤ S * Real.exp (-(E / W) / T.val) := mul_le_mul_of_nonneg_right hU (Real.exp_nonneg _)
    _ ≤ S * ∑ i, boltzmannWeight E₀ T i * p i := mul_le_mul_of_nonneg_left hj hS.le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [p, trialBoltzmannWeight, boltzmannWeight, E₀]
      field_simp

private theorem trialBoltzmannWeight_add_energy (T : Temperature) (E s e : ℝ) :
    trialBoltzmannWeight T s (E * s + e) =
      Real.exp (-E / T.val) * trialBoltzmannWeight T s e := by
  by_cases hs : s = 0
  · simp [trialBoltzmannWeight, hs]
  · unfold trialBoltzmannWeight
    rw [add_div, mul_div_cancel_right₀ _ hs]
    have hExponent : -(E + e / s) / T.val = -E / T.val + -(e / s) / T.val := by ring
    rw [hExponent, Real.exp_add]
    ring

/-- The finite family of hole traces bounds the full heat trace times
the lower bound on vacancy mass. The per-site trace estimate need
only hold on finite subfamilies of the original eigenbasis. -/
theorem sum_holeTrace_ge_of_cutoffTrials {I ι : Type*} [Fintype I] (T : Temperature)
    (E : ι → ℝ) (u e : I → ι → ℝ) (Q : I → ℝ)
    (hTrace : Summable (boltzmannWeight E T))
    (hu : ∀ i j, 0 ≤ u i j) (he : ∀ i j, 0 ≤ e i j)
    {W D : ℝ} (hW : 0 < W)
    (hU : ∀ j, W ≤ ∑ i, u i j) (hD : ∀ j, (∑ i, e i j) ≤ D)
    (hQ : ∀ i (s : Finset ι),
      (∑ j ∈ s, trialBoltzmannWeight T (u i j) (E j * u i j + e i j)) ≤ Q i) :
    (W * Real.exp (-(D / W) / T.val)) * partitionFunction E T ≤ ∑ i, Q i := by
  let C := W * Real.exp (-(D / W) / T.val)
  have hJ (j : ι) : C * boltzmannWeight E T j ≤
      ∑ i, trialBoltzmannWeight T (u i j) (E j * u i j + e i j) := by
    simp_rw [trialBoltzmannWeight_add_energy]
    rw [← Finset.mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (sum_trialBoltzmannWeight_ge_of_mass_energy T (fun i ↦ u i j) (fun i ↦ e i j)
        (fun i ↦ hu i j) (fun i ↦ he i j) hW (hU j) (hD j)) (boltzmannWeight_pos E T j).le
  have hs := hTrace.mul_left C
  have hBound (s : Finset ι) : (∑ j ∈ s, C * boltzmannWeight E T j) ≤ ∑ i, Q i := by
    calc
      _ ≤ ∑ j ∈ s, ∑ i, trialBoltzmannWeight T (u i j) (E j * u i j + e i j) :=
        Finset.sum_le_sum (fun j _ ↦ hJ j)
      _ = ∑ i, ∑ j ∈ s, trialBoltzmannWeight T (u i j) (E j * u i j + e i j) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hQ i s)
  change C * (∑' j, boltzmannWeight E T j) ≤ _
  rw [← hTrace.tsum_mul_left C]
  exact hs.tsum_le_of_sum_le hBound

end
end BoseEinstein

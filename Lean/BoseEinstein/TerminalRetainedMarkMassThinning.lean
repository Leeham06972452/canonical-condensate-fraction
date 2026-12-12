import BoseEinstein.MarkedSegmentCounting
import Mathlib.Probability.Moments.Variance

/-!
# Terminal marked counts and their thinning errors

At fixed paths the candidate vertices in a terminal cube form a finite
set. This file uses the actual Bernoulli marking law on all labels,
including when the eligibility windows overlap around the permutation.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The numeric indicator that a vertex is marked. -/
def terminalMarkIndicator (i : ι) (m : ι → Bool) : ℝ :=
  if m i = true then 1 else 0

/-- Marked vertices among fixed candidates in the terminal cube. -/
def terminalMarkedCount (s : Finset ι) (m : ι → Bool) : ℝ :=
  ∑ i ∈ s, terminalMarkIndicator i m

private instance (α : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (markLaw (ι := ι) α) := by
  unfold markLaw
  infer_instance

private theorem integral_markPattern (α : Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    (∫ m, ({m | ∀ i ∈ s, m i = true} : Set (ι → Bool)).indicator
      (fun _ ↦ (1 : ℝ)) m ∂markLaw α) = (α : ℝ) ^ s.card := by
  rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, measureReal_def,
    smul_eq_mul, mul_one, markLaw_all_marked, ENNReal.toReal_pow, ENNReal.coe_toReal]
  rfl

@[simp] private theorem integral_terminalMarkIndicator (α : Set.Icc (0 : ℝ) 1) (i : ι) :
    (∫ m, terminalMarkIndicator i m ∂markLaw α) = (α : ℝ) := by
  classical
  simpa [terminalMarkIndicator, Set.indicator] using integral_markPattern α ({i} : Finset ι)

private theorem integral_two_terminalMarkIndicators (α : Set.Icc (0 : ℝ) 1)
    {i j : ι} (hij : i ≠ j) :
    (∫ m, terminalMarkIndicator i m * terminalMarkIndicator j m ∂markLaw α) = (α : ℝ)^2 := by
  classical
  convert integral_markPattern α ({i, j} : Finset ι) using 1
  · congr 1
    ext m
    by_cases hi : m i = true <;> by_cases hj : m j = true <;>
      simp [terminalMarkIndicator, Set.indicator, hi, hj]
  · simp [hij]

omit [Fintype ι] in
private theorem terminalMarkIndicator_sq (i : ι) (m : ι → Bool) :
    terminalMarkIndicator i m ^ 2 = terminalMarkIndicator i m := by
  by_cases h : m i = true <;> simp [terminalMarkIndicator, h]

/-- The conditional mean of the terminal mark count is the candidate count
times the marking probability. -/
theorem integral_terminalMarkedCount (α : Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    (∫ m, terminalMarkedCount s m ∂markLaw α) = (s.card : ℝ) * α := by
  simp_rw [terminalMarkedCount, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp [nsmul_eq_mul]

/-- The variance conditional on the unmarked paths is the binomial variance. -/
theorem integral_terminalMarkedCount_centered_sq (α : Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    (∫ m, (terminalMarkedCount s m - (s.card : ℝ) * α) ^ 2 ∂markLaw α) =
      (s.card : ℝ) * α * (1 - (α : ℝ)) := by
  classical
  let X (i : ι) (m : ι → Bool) := terminalMarkIndicator i m - (α : ℝ)
  have hcentered (m : ι → Bool) :
      terminalMarkedCount s m - (s.card : ℝ) * α = ∑ i ∈ s, X i m := by
    simp [terminalMarkedCount, X, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hprod (i j : ι) : (∫ m, X i m * X j m ∂markLaw α) =
      if i = j then (α : ℝ) * (1 - (α : ℝ)) else 0 := by
    have heq (m : ι → Bool) : X i m * X j m = terminalMarkIndicator i m *
        terminalMarkIndicator j m - (α : ℝ) * terminalMarkIndicator i m -
        (α : ℝ) * terminalMarkIndicator j m + (α : ℝ)^2 := by
      dsimp [X]
      ring
    simp_rw [heq]
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_terminalMarkIndicator, integral_terminalMarkIndicator]
    simp only [integral_const, probReal_univ, one_smul]
    by_cases hij : i = j
    · subst j
      simp_rw [← pow_two, terminalMarkIndicator_sq]
      rw [integral_terminalMarkIndicator, ite_eq_left trivial]
      ring
    · rw [integral_two_terminalMarkIndicators α hij, ite_eq_right hij]
      ring
  simp_rw [hcentered, pow_two (∑ i ∈ s, X i _), Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), hprod]
  simp [nsmul_eq_mul, mul_assoc]

/-- The normalizing scale is the expected number of marks per unit density.
This gives the terminal-cube conditional variance bound also at `α = 1`. -/
theorem integral_terminalMarkedCount_normalized_centered_sq_le
    (α : Set.Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (s : Finset ι)
    {v : ℝ} (hv : 0 < v) :
    (∫ m, (terminalMarkedCount s m / ((α : ℝ) * v) - (s.card : ℝ) / v) ^ 2
      ∂markLaw α) ≤ ((s.card : ℝ) / v) / ((α : ℝ) * v) := by
  have hnorm (m : ι → Bool) :
      terminalMarkedCount s m / ((α : ℝ) * v) - (s.card : ℝ) / v =
        (terminalMarkedCount s m - (s.card : ℝ) * α) / ((α : ℝ) * v) := by
    field_simp
  simp_rw [hnorm, div_pow, integral_div, integral_terminalMarkedCount_centered_sq]
  calc
    _ ≤ ((s.card : ℝ) * α) / ((α : ℝ) * v) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    _ = _ := by field_simp

private def terminalMarkNeighbors [DecidableEq ι] (σ : Equiv.Perm ι) (P : ℕ) (i : ι) : Finset ι :=
  ((Finset.range P).image fun j ↦ (σ ^ (j + 1)) i) ∪
    ((Finset.range P).image fun j ↦ (σ⁻¹ ^ (j + 1)) i)

/-- A marked long-cycle center can fail only because another mark occurs in
its exclusion window. Repeated neighboring labels reduce the loss. -/
theorem integral_terminalEligibilityLoss_le (α : Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm ι) (P : ℕ) (s : Finset ι)
    (hlong : ∀ i ∈ s, ∀ j : ℕ, 0 < j → j ≤ P → (σ ^ j) i ≠ i) :
    (∫ m, ∑ i ∈ s, (terminalMarkIndicator i m -
        ({m | Eligible σ P m i} : Set (ι → Bool)).indicator (fun _ ↦ (1 : ℝ)) m)
      ∂markLaw α) ≤ 2 * (P : ℝ) * (α : ℝ)^2 * s.card := by
  classical
  let B (i : ι) := terminalMarkNeighbors σ P i
  have hFin (i : ι) : (B i).card ≤ 2 * P := by
    calc
      _ ≤ ((Finset.range P).image fun j ↦ (σ ^ (j + 1)) i).card +
          ((Finset.range P).image fun j ↦ (σ⁻¹ ^ (j + 1)) i).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * P := by
        have h := Finset.card_image_le (s := Finset.range P) (f := fun j ↦ (σ ^ (j + 1)) i)
        have h' := Finset.card_image_le (s := Finset.range P) (f := fun j ↦ (σ⁻¹ ^ (j + 1)) i)
        simp only [Finset.card_range] at h h'
        omega
  have hNotSelf (i : ι) (hi : i ∈ s) : i ∉ B i := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      exact hlong i hi (j + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) heq
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      apply hlong i hi (j + 1) (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [inv_pow] at heq
      exact (σ ^ (j + 1)).eq_symm_apply.mp heq.symm
  have hSum (i : ι) (m : ι → Bool) : terminalMarkIndicator i m -
      ({m | Eligible σ P m i} : Set (ι → Bool)).indicator (fun _ ↦ (1 : ℝ)) m ≤
      ∑ j ∈ B i, terminalMarkIndicator i m * terminalMarkIndicator j m := by
    have hnonneg (j : ι) : 0 ≤ terminalMarkIndicator i m * terminalMarkIndicator j m := by
      unfold terminalMarkIndicator
      positivity
    by_cases he : Eligible σ P m i
    · rw [Set.indicator_of_mem (show m ∈ {m | Eligible σ P m i} from he)]
      have hmark : terminalMarkIndicator i m = 1 := by simp [terminalMarkIndicator, he.1]
      rw [hmark, sub_self]
      apply Finset.sum_nonneg
      intro j _
      simp only [one_mul]
      unfold terminalMarkIndicator
      positivity
    by_cases hm : m i = true
    · have hHit : ∃ j ∈ B i, m j = true := by
        by_contra! h
        apply he
        refine ⟨hm, fun j hpos hle ↦ ⟨?_, ?_⟩⟩
        · have hj : (σ ^ j) i ∈ B i := by
            apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by congr 2; omega⟩
          simpa using h _ hj
        · have hj : (σ⁻¹ ^ j) i ∈ B i := by
            apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by congr 2; omega⟩
          simpa using h _ hj
      obtain ⟨j, hj, hmj⟩ := hHit
      simpa [terminalMarkIndicator, he, hm, hmj] using
        (Finset.single_le_sum (f := fun j ↦ terminalMarkIndicator i m * terminalMarkIndicator j m)
          (fun j _ ↦ hnonneg j) hj)
    · simp [terminalMarkIndicator, he, hm]
  calc
    _ ≤ ∫ m, ∑ i ∈ s, ∑ j ∈ B i, terminalMarkIndicator i m * terminalMarkIndicator j m
        ∂markLaw α :=
      integral_mono Integrable.of_finite Integrable.of_finite
        (fun m ↦ Finset.sum_le_sum (fun i _ ↦ hSum i m))
    _ = ∑ i ∈ s, ∑ j ∈ B i, ∫ m, terminalMarkIndicator i m * terminalMarkIndicator j m
        ∂markLaw α := by
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    _ ≤ ∑ _i ∈ s, 2 * (P : ℝ) * (α : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have heq (j : ι) (hj : j ∈ B i) :
          (∫ m, terminalMarkIndicator i m * terminalMarkIndicator j m ∂markLaw α) = (α : ℝ)^2 :=
        integral_two_terminalMarkIndicators α (fun h ↦ hNotSelf i hi (h ▸ hj))
      rw [Finset.sum_congr rfl heq]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFin i) (sq_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end
end BoseEinstein.MarkedSegment

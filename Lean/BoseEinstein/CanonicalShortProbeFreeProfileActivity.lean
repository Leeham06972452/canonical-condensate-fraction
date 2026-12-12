import BoseEinstein.CanonicalShortProbeProfileMultiplicity

/-! Exact removal of the cyclic root factors in the normalized free profile. -/

namespace BoseEinstein

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The physical free selected-sector sum has one factorial for each
cycle multiplicity once the rooted one-cycle bounds have been multiplied.
The factor giving one root per cyclic rotation cancels exactly. -/
theorem canonicalShortProbeFreeProfileTest_sum_le_of_rooted_cycle_products
    (b : Box) (T : Temperature) (D : Set (Torus b.side)) (Q : ℕ) (field : ℝ) (q : Fin Q → ℕ)
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = b.particles)
    (A : ℕ → ℝ≥0∞)
    (hW : ∀ κ : Equiv.Perm (Fin b.particles), canonicalShortProbeMatchesProfile q κ →
      (∫⁻ p, canonicalShortProbeFreeProfileTest b T D Q field q κ p
        ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) κ) ≤
        ((canonicalFullCycleType κ).map (fun n : ℕ ↦ (n : ℝ≥0∞) * A n)).prod) :
    (∑ κ : Equiv.Perm (Fin b.particles), ∫⁻ p, canonicalShortProbeFreeProfileTest b T D Q field q κ p
      ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) κ) / (b.particles.factorial : ℝ≥0∞) ≤
      ∏ j : Fin Q, A (j.val + 1) ^ q j / ((q j).factorial : ℝ≥0∞) := by
  let W (κ : Equiv.Perm (Fin b.particles)) := ∫⁻ p, canonicalShortProbeFreeProfileTest b T D Q field q κ p
    ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) κ
  have hZero (κ : Equiv.Perm (Fin b.particles)) (hκ : ¬canonicalShortProbeMatchesProfile q κ) : W κ = 0 := by
    unfold W canonicalShortProbeFreeProfileTest
    unfold canonicalShortProbeMatchesProfile at hκ
    simp only [ite_eq_right hκ, lintegral_zero]
  by_cases hEmpty : ∃ σ : Equiv.Perm (Fin b.particles), canonicalShortProbeMatchesProfile q σ
  swap
  · change (∑ κ, W κ) / _ ≤ _
    have hAll (κ : Equiv.Perm (Fin b.particles)) : W κ = 0 := hZero κ (fun h ↦ hEmpty ⟨κ, h⟩)
    simp only [hAll, Finset.sum_const_zero, ENNReal.zero_div, zero_le]
  obtain ⟨σ, hσ⟩ := hEmpty
  let ν := canonicalFullCycleType σ
  let S := Finset.univ.filter (fun κ : Equiv.Perm (Fin b.particles) ↦ canonicalFullCycleType κ = ν)
  have hAll : (∑ κ, W κ) = ∑ κ ∈ S, W κ := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun κ _ hk ↦ hZero κ fun hm ↦ hk
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canonicalShortProbeMatchesProfile_iff_fullType hN hσ).mp hm⟩)
  change (∑ κ, W κ) / _ ≤ _
  rw [hAll]
  refine (canonicalFullCycleType_weighted_sum_div_factorial_le σ W
    ((ν.map (fun n : ℕ ↦ (n : ℝ≥0∞) * A n)).prod) (fun κ hκ ↦ ?_)).trans_eq ?_
  · have h := hW κ ((canonicalShortProbeMatchesProfile_iff_fullType hN hσ).mpr hκ)
    rwa [hκ] at h
  · let l (j : Fin Q) := j.val + 1
    let C := Finset.univ.image l
    have hl : Function.Injective l := fun i j hij ↦ Fin.ext (Nat.add_right_cancel hij)
    have hSub : ν.toFinset ⊆ C := by
      intro n hn
      obtain ⟨j, rfl⟩ := canonicalFullCycleType_mem_of_matches hN hσ (Multiset.mem_toFinset.mp hn)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hExpand : ((ν.map (fun n : ℕ ↦ (n : ℝ≥0∞) * A n)).prod) =
        ∏ j : Fin Q, ((l j : ℝ≥0∞) * A (l j)) ^ q j := by
      rw [Finset.prod_multiset_map_count]
      calc
        _ = ∏ n ∈ C, ((n : ℝ≥0∞) * A n) ^ ν.count n := Finset.prod_subset hSub (fun n _ hn ↦ by
          rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hn (Multiset.mem_toFinset.mpr h)), pow_zero])
        _ = _ := by
          rw [Finset.prod_image (fun _ _ _ _ he ↦ hl he)]
          exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun d : ℕ ↦ ((l j : ℝ≥0∞) * A (l j)) ^ d)
            (canonicalFullCycleType_count_of_matches hN hσ j)
    have hDen : (canonicalCycleTypeDenominator ν : ℝ≥0∞) =
        ∏ j : Fin Q, (l j : ℝ≥0∞) ^ q j * ((q j).factorial : ℝ≥0∞) := by
      exact_mod_cast canonicalCycleTypeDenominator_of_matches hN hσ
    let B := canonicalCycleTypeDenominator ν
    have hB : (B : ℝ≥0∞) ≠ 0 := by
      rw [hDen]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by dsimp only [l]; positivity)
    let H := ∏ j : Fin Q, A (l j) ^ q j / ((q j).factorial : ℝ≥0∞)
    have hMultiply : H * (B : ℝ≥0∞) = ((ν.map (fun n : ℕ ↦ (n : ℝ≥0∞) * A n)).prod) := by
      dsimp only [H, B]
      rw [hDen, hExpand, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      calc
        _ = (l j : ℝ≥0∞) ^ q j *
            ((A (l j) ^ q j / ((q j).factorial : ℝ≥0∞)) * ((q j).factorial : ℝ≥0∞)) := by ac_rfl
        _ = _ := by rw [ENNReal.div_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_pow]
    change ((ν.map (fun n : ℕ ↦ (n : ℝ≥0∞) * A n)).prod) / (B : ℝ≥0∞) = H
    rw [← hMultiply, ENNReal.mul_div_cancel_right hB (ENNReal.natCast_ne_top _)]

end
end BoseEinstein

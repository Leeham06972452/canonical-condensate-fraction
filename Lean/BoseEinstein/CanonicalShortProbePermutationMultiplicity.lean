import BoseEinstein.CanonicalShortProbeCycleType

/-! The exact factorial coefficient of a physical closing-permutation type. -/

namespace BoseEinstein

open Classical Equiv.Perm
open scoped ENNReal

noncomputable section

/-- The denominator for all cycles of a given physical type, with one
cyclic factor per cycle and a factorial for each repeated length. -/
def canonicalCycleTypeDenominator (ν : Multiset ℕ) : ℕ :=
  ν.prod * ∏ j ∈ ν.toFinset, (ν.count j).factorial

private theorem canonicalCycleTypeDenominator_eq_centralizer {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    canonicalCycleTypeDenominator (canonicalFullCycleType σ) =
      (N - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ n ∈ σ.cycleType.toFinset, (σ.cycleType.count n).factorial := by
  let c := N - σ.cycleType.sum
  let m := σ.cycleType
  have hOne : 1 ∉ m := fun h ↦ (by omega : ¬(2 : ℕ) ≤ 1) (two_le_of_mem_cycleType h)
  rw [canonicalCycleTypeDenominator, canonicalFullCycleType_eq]
  change (Multiset.replicate c 1 + m).prod * (∏ j ∈ (Multiset.replicate c 1 + m).toFinset,
    ((Multiset.replicate c 1 + m).count j).factorial) = _
  rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul]
  change m.prod * (∏ j ∈ (Multiset.replicate c 1 + m).toFinset,
    ((Multiset.replicate c 1 + m).count j).factorial) = c.factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial
  by_cases hZero : c = 0
  · rw [hZero, Multiset.replicate_zero, zero_add, Nat.factorial_zero, one_mul]
  have hSupport : (Multiset.replicate c 1 + m).toFinset = insert 1 m.toFinset := by
    ext n
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_insert, Multiset.mem_replicate]
    exact or_congr (and_iff_right hZero) Iff.rfl
  rw [hSupport, Finset.prod_insert (by rwa [Multiset.mem_toFinset])]
  rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero_of_notMem hOne, add_zero]
  have hRest : (∏ j ∈ m.toFinset, ((Multiset.replicate c 1 + m).count j).factorial) =
      ∏ j ∈ m.toFinset, (m.count j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj₁ : 1 ≠ j := fun h ↦ hOne (h.symm ▸ Multiset.mem_toFinset.mp hj)
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hj₁, zero_add]
  rw [hRest]
  change m.prod * (c.factorial * _) = c.factorial * m.prod * _
  ac_rfl

theorem canonicalFullCycleType_eq_iff_nontrivial_eq {N : ℕ} {σ τ : Equiv.Perm (Fin N)} :
    canonicalFullCycleType σ = canonicalFullCycleType τ ↔ σ.cycleType = τ.cycleType := by
  constructor
  · intro h
    simpa only [canonicalFullCycleType_filter_nontrivial] using
      congrArg (fun m : Multiset ℕ ↦ m.filter (fun n ↦ 1 < n)) h
  · intro h
    rw [canonicalFullCycleType_eq, canonicalFullCycleType_eq, h]

/-- The exact number of labelled permutations of a realized physical type
times its unrooted-cycle denominator is `N!`. -/
theorem card_canonicalFullCycleType_mul_denominator {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ)).card *
      canonicalCycleTypeDenominator (canonicalFullCycleType σ) = N.factorial := by
  have hSet : Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ) =
      Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ τ.cycleType = σ.cycleType) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalFullCycleType_eq_iff_nontrivial_eq]
  rw [hSet, canonicalCycleTypeDenominator_eq_centralizer]
  have hReal : σ.cycleType.sum ≤ Fintype.card (Fin N) ∧ ∀ j ∈ σ.cycleType, 2 ≤ j :=
    ⟨sum_cycleType_le σ, fun _ hj ↦ two_le_of_mem_cycleType hj⟩
  have h := card_of_cycleType_mul_eq (Fin N) σ.cycleType
  rw [ite_eq_left hReal, Fintype.card_fin] at h
  exact h

/-- Averaging a nonnegative integrable weight over a realized permutation
type keeps precisely the inverse multiplicity denominator. -/
theorem canonicalFullCycleType_weighted_sum_div_factorial_le {N : ℕ} (σ : Equiv.Perm (Fin N))
    (W : Equiv.Perm (Fin N) → ℝ≥0∞) (A : ℝ≥0∞)
    (hW : ∀ τ, canonicalFullCycleType τ = canonicalFullCycleType σ → W τ ≤ A) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ),
      W τ) / (N.factorial : ℝ≥0∞) ≤
      A / (canonicalCycleTypeDenominator (canonicalFullCycleType σ) : ℝ≥0∞) := by
  let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ canonicalFullCycleType τ = canonicalFullCycleType σ)
  let B := canonicalCycleTypeDenominator (canonicalFullCycleType σ)
  have hCard : (S.card : ℝ≥0∞) * (B : ℝ≥0∞) = N.factorial := by
    exact_mod_cast card_canonicalFullCycleType_mul_denominator σ
  have hS : (S.card : ℝ≥0∞) ≠ 0 := by
    have hPositive := Finset.card_pos.mpr (show S.Nonempty from ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    exact_mod_cast hPositive.ne'
  calc
    _ ≤ (∑ _τ ∈ S, A) / (N.factorial : ℝ≥0∞) := ENNReal.div_le_div_right
      (Finset.sum_le_sum fun τ hτ ↦ hW τ (Finset.mem_filter.mp hτ).2) _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hCard, div_eq_mul_inv,
        ENNReal.mul_inv (.inl hS) (.inl (ENNReal.natCast_ne_top _))]
      calc
        _ = ((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) * (A * (B : ℝ≥0∞)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hS (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]

end
end BoseEinstein

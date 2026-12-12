import BoseEinstein.CanonicalShortProbePermutationMultiplicity
import BoseEinstein.CanonicalShortProbeFreeCycleProduct

/-! Matching a selected-sector profile to the exact closing-permutation multiplicity. -/

namespace BoseEinstein

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The full short-cycle profile in a selected sector, as a function of
the allowed length minus one. -/
def canonicalShortProbeMatchesProfile {N Q : ℕ} (q : Fin Q → ℕ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ j, (canonicalShortCycleMultiplicity Q (canonicalShortCycleSets σ Q) j).val = q j

private theorem canonicalShortCycleSets_eq_full_of_matches {N Q : ℕ} {q : Fin Q → ℕ}
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = N) {σ : Equiv.Perm (Fin N)}
    (h : canonicalShortProbeMatchesProfile q σ) :
    canonicalShortCycleSets σ Q = canonicalShortCycleSets σ N := by
  have hSize := canonicalShortCycleUnion_card_eq_profileSize σ
    (Finset.Subset.refl (canonicalShortCycleSets σ Q))
  have hCard : ((canonicalShortCycleSets σ Q).biUnion id).card = N := by
    rw [hSize, canonicalShortCycleProfileSize]
    unfold canonicalShortProbeMatchesProfile at h
    simp_rw [h]
    exact hN
  have hFull := Finset.eq_univ_of_card _ (by rw [hCard, Fintype.card_fin] :
    ((canonicalShortCycleSets σ Q).biUnion id).card = Fintype.card (Fin N))
  rw [canonicalShortCycleSets_biUnion] at hFull
  have hAll (i : Fin N) : rootedCycleLength σ i ≤ Q := by
    have hi : i ∈ Finset.univ.filter (fun j : Fin N ↦ rootedCycleLength σ j ≤ Q) :=
      hFull.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hFilter (K : ℕ) (hK : ∀ i, rootedCycleLength σ i ≤ K) :
      Finset.univ.filter (fun i ↦ rootedCycleLength σ i ≤ K) = Finset.univ := Finset.filter_true_of_mem fun i _ ↦ hK i
  unfold canonicalShortCycleSets
  rw [hFilter Q hAll, hFilter N (rootedCycleLength_le σ)]

theorem canonicalFullCycleType_count_of_matches {N Q : ℕ} {q : Fin Q → ℕ}
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = N) {σ : Equiv.Perm (Fin N)}
    (h : canonicalShortProbeMatchesProfile q σ) (j : Fin Q) :
    (canonicalFullCycleType σ).count (j.val + 1) = q j := by
  rw [canonicalFullCycleType_count_eq_collection, ← canonicalShortCycleSets_eq_full_of_matches hN h]
  exact h j

theorem canonicalFullCycleType_mem_of_matches {N Q : ℕ} {q : Fin Q → ℕ}
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = N) {σ : Equiv.Perm (Fin N)}
    (h : canonicalShortProbeMatchesProfile q σ) {n : ℕ} (hn : n ∈ canonicalFullCycleType σ) :
    ∃ j : Fin Q, j.val + 1 = n := by
  rw [canonicalFullCycleType, ← canonicalShortCycleSets_eq_full_of_matches hN h] at hn
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show s ∈ canonicalShortCycleSets σ Q from hs)
  have hPos : 0 < (canonicalCycleLabels σ i).card :=
    Finset.card_pos.mpr ⟨i, mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl⟩
  have hLength : (canonicalCycleLabels σ i).card ≤ Q := by
    simpa only [canonicalCycleLabels, ← rootedCycleLength_eq_card_sameCycle] using (Finset.mem_filter.mp hi).2
  exact ⟨⟨(canonicalCycleLabels σ i).card - 1, by omega⟩, by simp; omega⟩

/-- On the sector of exactly the number of labels specified by the profile,
matching the short profile means belonging to one full cycle type. -/
theorem canonicalShortProbeMatchesProfile_iff_fullType {N Q : ℕ} {q : Fin Q → ℕ}
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = N) {σ τ : Equiv.Perm (Fin N)}
    (hσ : canonicalShortProbeMatchesProfile q σ) :
    canonicalShortProbeMatchesProfile q τ ↔ canonicalFullCycleType τ = canonicalFullCycleType σ := by
  constructor
  · intro hτ
    apply Multiset.ext.mpr
    intro n
    by_cases hn : ∃ j : Fin Q, j.val + 1 = n
    · obtain ⟨j, rfl⟩ := hn
      rw [canonicalFullCycleType_count_of_matches hN hτ, canonicalFullCycleType_count_of_matches hN hσ]
    · rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hn (canonicalFullCycleType_mem_of_matches hN hτ h)),
        Multiset.count_eq_zero_of_notMem (fun h ↦ hn (canonicalFullCycleType_mem_of_matches hN hσ h))]
  · intro hEq
    have hAll (i : Fin N) : rootedCycleLength τ i ≤ Q := by
      have hi : rootedCycleLength τ i ∈ canonicalFullCycleType τ := by
        unfold canonicalFullCycleType
        refine Multiset.mem_map.mpr ⟨canonicalCycleLabels τ i, ?_, (rootedCycleLength_eq_card_sameCycle τ i).symm⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le τ i⟩, rfl⟩
      rw [hEq] at hi
      obtain ⟨j, hj⟩ := canonicalFullCycleType_mem_of_matches hN hσ hi
      have := j.isLt
      omega
    have hSets : canonicalShortCycleSets τ Q = canonicalShortCycleSets τ N := by
      have hFilter (K : ℕ) (hK : ∀ i, rootedCycleLength τ i ≤ K) :
          Finset.univ.filter (fun i ↦ rootedCycleLength τ i ≤ K) = Finset.univ := Finset.filter_true_of_mem fun i _ ↦ hK i
      unfold canonicalShortCycleSets
      rw [hFilter Q hAll, hFilter N (rootedCycleLength_le τ)]
    intro j
    change ((canonicalShortCycleSets τ Q).filter (fun s ↦ s.card = j.val + 1)).card = q j
    rw [hSets, ← canonicalFullCycleType_count_eq_collection, hEq, canonicalFullCycleType_count_of_matches hN hσ j]

/-- The rooted and repeated-length factors in a realized profile reduce
to a product of powers and factorials indexed by its allowed lengths. -/
theorem canonicalCycleTypeDenominator_of_matches {N Q : ℕ} {q : Fin Q → ℕ}
    (hN : ∑ j : Fin Q, (j.val + 1) * q j = N) {σ : Equiv.Perm (Fin N)}
    (h : canonicalShortProbeMatchesProfile q σ) :
    canonicalCycleTypeDenominator (canonicalFullCycleType σ) =
      ∏ j : Fin Q, (j.val + 1) ^ q j * (q j).factorial := by
  let ν := canonicalFullCycleType σ
  let l (j : Fin Q) := j.val + 1
  let C := Finset.univ.image l
  have hl : Function.Injective l := fun i j hij ↦ Fin.ext (Nat.add_right_cancel hij)
  have hSub : ν.toFinset ⊆ C := by
    intro n hn
    obtain ⟨j, rfl⟩ := canonicalFullCycleType_mem_of_matches hN h (Multiset.mem_toFinset.mp hn)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hFac : (∏ n ∈ C, (ν.count n).factorial) = ∏ n ∈ ν.toFinset, (ν.count n).factorial := by
    symm
    exact Finset.prod_subset hSub (fun n _ hn ↦ by
      rw [Multiset.count_eq_zero_of_notMem (fun h ↦ hn (Multiset.mem_toFinset.mpr h)), Nat.factorial_zero])
  change ν.prod * (∏ n ∈ ν.toFinset, (ν.count n).factorial) = _
  rw [Finset.prod_multiset_count_of_subset ν C hSub, ← hFac, ← Finset.prod_mul_distrib,
    Finset.prod_image (fun _ _ _ _ he ↦ hl he)]
  apply Finset.prod_congr rfl
  intro j _
  rw [show ν.count (l j) = q j from canonicalFullCycleType_count_of_matches hN h j]

end
end BoseEinstein

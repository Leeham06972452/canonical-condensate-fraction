import BoseEinstein.CanonicalTerminalShortCycleMean
import BoseEinstein.LongPathLowerBoundCycleDeletion
import BoseEinstein.OpenCycleRatio

/-! # Bath labels after removing a rooted cycle -/

namespace BoseEinstein

open Classical Equiv.Perm
open scoped ENNReal
open private rootedTailBasePermutation rootedTailBase_word rootedTailBase_length
  from BoseEinstein.RootedTailCoordinates

noncomputable section

private theorem loopPermutationOfBlocks_zpow_inl {N m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin N) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (i : Fin m) (z : ℤ) :
    (loopPermutationOfBlocks e τ κ ^ z) (e (.inl i)) = e (.inl ((τ ^ z) i)) := by
  change ((e.permCongrHom (sumCongrHom (Fin m) (Fin k) (τ, κ))) ^ z) (e (.inl i)) = _
  rw [← map_zpow, ← map_zpow]
  simp [Equiv.permCongr_apply, show (τ, κ) ^ z = (τ ^ z, κ ^ z) from rfl]

/-- A vertex on the bath side has precisely its inherited bath cycle
length after the distinguished cycle has been removed. -/
theorem rootedCycleLength_loopPermutationOfBlocks_inl {N m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin N) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (i : Fin m) :
    rootedCycleLength (loopPermutationOfBlocks e τ κ) (e (.inl i)) = rootedCycleLength τ i := by
  rw [rootedCycleLength_eq_card_sameCycle, rootedCycleLength_eq_card_sameCycle]
  let a : Fin m ↪ Fin N := ⟨fun j ↦ e (.inl j), e.injective.comp Sum.inl_injective⟩
  let σ := loopPermutationOfBlocks e τ κ
  have hMap : (Finset.univ.filter (τ.SameCycle i)).map a = Finset.univ.filter (σ.SameCycle (a i)) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨z, hz⟩, rfl⟩
      exact ⟨z, (loopPermutationOfBlocks_zpow_inl e τ κ i z).trans (congrArg a hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨(τ ^ z) i, ⟨z, rfl⟩, (loopPermutationOfBlocks_zpow_inl e τ κ i z).symm.trans hz⟩
  exact (congrArg Finset.card hMap).symm.trans (Finset.card_map a)

/-- The rooted-cycle block is a single cycle in the original permutation. -/
theorem rootedTail_sameCycle_inr {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) (j : Fin (n + 1)) :
    (rootedCycleCombine ⟨l.val, l.property.1, π⟩).SameCycle root (rootedTailLabelEquiv l (.inr j)) := by
  apply (mem_rootedCycleWord_iff _ _ _).mp
  rw [rootedCycleWord_combine, ← rootedTailBase_word l]
  exact (rootedCycleIndexEquiv (rootedTailBasePermutation l) root (finCongr (rootedTailBase_length l).symm j)).property

/-- The inherited bath permutation reconstitutes the original permutation
when joined with the rooted rotation at the prescribed labels. -/
theorem rootedTail_loopPermutationOfBlocks_eq {N n : ℕ} {root : Fin N} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) :
    loopPermutationOfBlocks (rootedTailLabelEquiv l) ((rootedTailBathIndexEquiv l).symm.permCongr π)
      (finRotate (n + 1)) = rootedCycleCombine ⟨l.val, l.property.1, π⟩ := by
  ext k
  obtain ⟨j, rfl⟩ := (rootedTailLabelEquiv l).surjective k
  cases j with
  | inl i => rw [loopPermutationOfBlocks_apply_inl, rootedTailLabelEquiv_bath_apply]
  | inr i => rw [loopPermutationOfBlocks_apply_inr, rootedTailLabelEquiv_cycle_apply]

/-- Summing any remaining bath observable over the inherited permutations
costs the number of ordered tails of the first rooted cycle. -/
theorem sum_rootedCycle_at_length_le_bathFunctional {N : ℕ} (root : Fin N) (n : ℕ)
    (F : Equiv.Perm (Fin N) → ℝ≥0∞) (G : Equiv.Perm (Fin (N - (n + 1))) → ℝ≥0∞)
    (hF : ∀ (l : RootedTail root (n + 1)) (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}),
      F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) ≤ G ((rootedTailBathIndexEquiv l).symm.permCongr π)) :
    (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = n + 1}, F σ.val) ≤
      ((N - 1).descFactorial n : ℝ≥0∞) * ∑ τ, G τ := by
  let L := RootedTail root (n + 1)
  let P (l : L) := Equiv.Perm {i : Fin N // i ∉ root :: l.val}
  let E := rootedPermutationTailEquiv root (Nat.zero_lt_succ n)
  calc
    _ = ∑ p : Sigma P, F (rootedCycleCombine ⟨p.1.val, p.1.property.1, p.2⟩) := by
      refine (E.symm.sum_comp (fun σ ↦ F σ.val)).symm.trans ?_
      apply Finset.sum_congr rfl
      rintro ⟨l, π⟩ _
      exact congrArg F (rootedPermutationTailEquiv_symm_val root (Nat.zero_lt_succ n) l π)
    _ = ∑ l : L, ∑ π : P l, F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) :=
      Fintype.sum_sigma' (fun (l : L) (π : P l) ↦ F (rootedCycleCombine ⟨l.val, l.property.1, π⟩))
    _ ≤ ∑ l : L, ∑ π : P l, G ((rootedTailBathIndexEquiv l).symm.permCongr π) :=
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun π _ ↦ hF l π
    _ = ∑ _l : L, ∑ τ, G τ :=
      Finset.sum_congr rfl fun l _ ↦ ((rootedTailBathIndexEquiv l).symm.permCongr).sum_comp G
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rootedTail, Nat.add_sub_cancel]

end
end BoseEinstein

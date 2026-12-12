import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Labels on a distinguished permutation cycle

The open-cycle estimate uses an ordered choice of the other labels on
the distinguished cycle. Multiplying this number of choices by the
permutation factorial in the bath gives the factorial in the rooted
normalization in Section 2.
-/

namespace BoseEinstein

open scoped Nat

noncomputable section

abbrev RootedCycleLabels {N : ℕ} (root : Fin N) (k : ℕ) :=
  Fin (k - 1) ↪ {i : Fin N // i ≠ root}

private theorem card_excluding_root {N : ℕ} (root : Fin N) :
    Fintype.card {i : Fin N // i ≠ root} = N - 1 := by
  rw [Fintype.card_subtype_compl (· = root), Fintype.card_fin]
  have h : Fintype.card {i : Fin N // i = root} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨root, rfl⟩, fun i ↦ Subtype.ext i.property⟩
  rw [h]

theorem card_rootedCycleLabels {N : ℕ} (root : Fin N) (k : ℕ) :
    Fintype.card (RootedCycleLabels root k) = (N - 1).descFactorial (k - 1) := by
  change Fintype.card (Fin (k - 1) ↪ {i : Fin N // i ≠ root}) = _
  rw [Fintype.card_embedding_eq, Fintype.card_fin, card_excluding_root]

abbrev CycleBathLabels {N k : ℕ} {root : Fin N} (w : RootedCycleLabels root k) :=
  (Set.range w)ᶜ

private theorem card_cycleBathLabels {N k : ℕ} {root : Fin N} (hk : 0 < k)
    (w : RootedCycleLabels root k) :
    Fintype.card (CycleBathLabels w) = N - k := by
  classical
  change Fintype.card ↑((Set.range w)ᶜ) = _
  rw [Fintype.card_compl_set, Fintype.card_range w, card_excluding_root, Fintype.card_fin]
  omega

/-- The number of ordered rooted-cycle labels together with the
permutation of the other particles. -/
theorem card_rootedCycle_with_bath {N k : ℕ} (root : Fin N) (hk : 0 < k) (hkN : k ≤ N) :
    Fintype.card (Σ w : RootedCycleLabels root k, Equiv.Perm (CycleBathLabels w)) = (N - 1)! := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_perm, card_cycleBathLabels hk, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, card_rootedCycleLabels]
  have h : k - 1 ≤ N - 1 := by omega
  have hdiff : N - 1 - (k - 1) = N - k := by omega
  simpa only [hdiff, mul_comm] using Nat.factorial_mul_descFactorial h

end
end BoseEinstein

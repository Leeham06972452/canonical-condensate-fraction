import BoseEinstein.LoopSplit

/-!
# Removing a fixed label of a closing permutation

The other labels are relabelled by a fixed bijection with the smaller
particle sector. The fixed-point count drops by one under deletion.
-/

namespace BoseEinstein

noncomputable section

/-- Identify the inserted singleton with the distinguished full-system label. -/
def singletonLabelSplit {m : ℕ} (i : Fin (m + 1)) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (Equiv.swap (Fin.last m) i)

@[simp] theorem singletonLabelSplit_inr {m : ℕ} (i : Fin (m + 1)) (s : Fin 1) :
    singletonLabelSplit i (.inr s) = i := by
  rw [Subsingleton.elim s (0 : Fin 1)]
  change Equiv.swap (Fin.last m) i (finSumFinEquiv (.inr 0)) = i
  rw [show finSumFinEquiv (.inr 0) = Fin.last m from rfl, Equiv.swap_apply_left]

/-- Adjoin a fixed label to a bath permutation. -/
def adjoinSingletonPermutation {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (singletonLabelSplit i).permCongr (τ.sumCongr (1 : Equiv.Perm (Fin 1)))

@[simp] theorem adjoinSingletonPermutation_bath {m : ℕ} (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    adjoinSingletonPermutation i τ (singletonLabelSplit i (.inl j)) =
      singletonLabelSplit i (.inl (τ j)) := by
  simp [adjoinSingletonPermutation, Equiv.permCongr_apply]

@[simp] theorem adjoinSingletonPermutation_fixed {m : ℕ} (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) : adjoinSingletonPermutation i τ i = i := by
  let e := singletonLabelSplit i
  have h : adjoinSingletonPermutation i τ (e (.inr 0)) = e (.inr 0) := by
    simp only [adjoinSingletonPermutation, e, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  simpa only [e, singletonLabelSplit_inr] using h

theorem adjoinSingletonPermutation_injective {m : ℕ} (i : Fin (m + 1)) :
    Function.Injective (adjoinSingletonPermutation i) := by
  intro τ υ h
  apply Equiv.ext
  intro j
  have hj := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (singletonLabelSplit i (.inl j))) h
  simpa only [adjoinSingletonPermutation_bath, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] using hj

theorem exists_adjoinSingletonPermutation {m : ℕ} (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (hfix : σ i = i) :
    ∃ τ, adjoinSingletonPermutation i τ = σ := by
  let e := singletonLabelSplit i
  have h (j : Fin m) : ∃ k : Fin m, σ (e (.inl j)) = e (.inl k) := by
    obtain ⟨a, ha⟩ := e.surjective (σ (e (.inl j)))
    cases a with
    | inl k => exact ⟨k, ha.symm⟩
    | inr k =>
      have hki : e (.inr k) = i := singletonLabelSplit_inr i k
      rw [hki, ← hfix] at ha
      have hji : e (.inl j) = e (.inr k) := (σ.injective ha).symm.trans hki.symm
      exact (Sum.inl_ne_inr (e.injective hji)).elim
  choose f hf using h
  have hinj : Function.Injective f := by
    intro j k hEq
    have hjk : σ (e (.inl j)) = σ (e (.inl k)) := by rw [hf j, hf k, hEq]
    exact Sum.inl.inj (e.injective (σ.injective hjk))
  let τ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  intro j
  obtain ⟨a, rfl⟩ := e.surjective j
  cases a with
  | inl k =>
    exact (adjoinSingletonPermutation_bath i τ k).trans (hf k).symm
  | inr k =>
    change adjoinSingletonPermutation i τ (singletonLabelSplit i (.inr k)) =
      σ (singletonLabelSplit i (.inr k))
    rw [singletonLabelSplit_inr, adjoinSingletonPermutation_fixed, hfix]

/-- Number of singleton cycles in the closing permutation. -/
def singletonCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ i, if σ i = i then 1 else 0

theorem singletonCount_le {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    singletonCount σ ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℕ) := Finset.sum_le_sum (fun i _ ↦ by split <;> omega)
    _ = _ := by simp

theorem singletonCount_pos_of_fixed {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (hi : σ i = i) : 0 < singletonCount σ := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin m ↦ if σ j = j then (1 : ℕ) else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simp only [hi, ite_true] at h
  exact h

@[simp] theorem singletonCount_adjoin {m : ℕ} (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) : singletonCount (adjoinSingletonPermutation i τ) = singletonCount τ + 1 := by
  classical
  let e := singletonLabelSplit i
  let σ := adjoinSingletonPermutation i τ
  change (∑ j, if σ j = j then 1 else 0) = singletonCount τ + 1
  rw [← e.sum_comp (fun j ↦ if σ j = j then (1 : ℕ) else 0), Fintype.sum_sum_type]
  simp only [e, σ, adjoinSingletonPermutation_bath, EmbeddingLike.apply_eq_iff_eq,
    Sum.inl.injEq, singletonLabelSplit_inr, adjoinSingletonPermutation_fixed, ite_true,
    Fin.sum_univ_one, singletonCount]

end
end BoseEinstein

import BoseEinstein.Occupation

/-!
# Assignments and joint occupations

An assignment gives one integer momentum to each labelled particle. Its
occupation count classifies the orbits of assignments under relabelling.
-/

namespace BoseEinstein

noncomputable section

abbrev ModeAssignment (N : ℕ) := Fin N → Mode

/-- Forget the particle labels, retaining multiplicities of the momenta. -/
def assignmentOccupation {N : ℕ} (k : ModeAssignment N) : Occupation N where
  counts := ((List.ofFn k : List Mode) : Multiset Mode).toFinsupp
  total := by
    exact (Multiset.toFinsupp_sum_eq (List.ofFn k : Multiset Mode)).trans (by simp)

theorem assignmentOccupation_count {N : ℕ} (k : ModeAssignment N) (q : Mode) :
    (assignmentOccupation k).counts q = Fintype.card {i : Fin N // k i = q} := by
  classical
  rw [Fintype.card_subtype]
  change ((List.ofFn k : Multiset Mode).toFinsupp) q =
    (Finset.univ.filter (fun i : Fin N ↦ k i = q)).card
  rw [Multiset.toFinsupp_apply, ← Fin.univ_val_map, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map]
  change (Multiset.filter ((fun x => q = x) ∘ k) Finset.univ.val).card =
    (Multiset.filter (fun i : Fin N ↦ k i = q) Finset.univ.val).card
  congr 1
  exact Multiset.filter_congr (fun i _ ↦ eq_comm)

private theorem occupation_eq_of_counts_eq {N : ℕ} {n m : Occupation N}
    (h : n.counts = m.counts) : n = m := by
  cases n
  cases m
  cases h
  rfl

@[simp] theorem assignmentOccupation_perm {N : ℕ} (k : ModeAssignment N)
    (σ : Equiv.Perm (Fin N)) : assignmentOccupation (k ∘ σ) = assignmentOccupation k := by
  apply occupation_eq_of_counts_eq
  have h : (List.ofFn (k ∘ σ) : Multiset Mode) = (List.ofFn k : Multiset Mode) :=
    Quot.sound (σ.ofFn_comp_perm k)
  exact congrArg Multiset.toFinsupp h

theorem assignmentOccupation_surjective (N : ℕ) :
    Function.Surjective (assignmentOccupation (N := N)) := by
  intro n
  obtain ⟨l, hl⟩ := Quotient.exists_rep n.counts.toMultiset
  change (l : Multiset Mode) = n.counts.toMultiset at hl
  have hLength : l.length = N := by
    change (l : Multiset Mode).card = N
    rw [hl, Finsupp.card_toMultiset]
    exact n.total
  refine ⟨(fun i ↦ l.get (Fin.cast hLength.symm i)), occupation_eq_of_counts_eq ?_⟩
  change (List.ofFn (fun i : Fin N ↦ l.get (Fin.cast hLength.symm i)) :
    Multiset Mode).toFinsupp = n.counts
  rw [Multiset.toFinsupp_eq_iff, ← hl]
  congr 1
  subst N
  exact List.ofFn_get l

/-- Two labelled assignments give the same observed occupation exactly
when one is obtained by permuting the particles of the other. -/
theorem assignmentOccupation_eq_iff {N : ℕ} (k l : ModeAssignment N) :
    assignmentOccupation k = assignmentOccupation l ↔
      ∃ σ : Equiv.Perm (Fin N), l = k ∘ σ := by
  constructor
  · intro h
    have hfiber (q : Mode) :
        Fintype.card {i : Fin N // l i = q} = Fintype.card {i : Fin N // k i = q} := by
      rw [← assignmentOccupation_count, ← assignmentOccupation_count, h]
    let e (q : Mode) : {i : Fin N // l i = q} ≃ {i : Fin N // k i = q} :=
      (Fintype.equivFinOfCardEq (hfiber q)).trans (Fintype.equivFin _).symm
    refine ⟨Equiv.ofFiberEquiv e, funext (fun i ↦ ?_)⟩
    exact (Equiv.ofFiberEquiv_map e i).symm
  · rintro ⟨σ, rfl⟩
    exact (assignmentOccupation_perm k σ).symm

/-- The finite set of labelled assignments for a given occupation. -/
abbrev AssignmentFiber {N : ℕ} (n : Occupation N) :=
  {k : ModeAssignment N // assignmentOccupation k = n}

noncomputable instance {N : ℕ} (n : Occupation N) : Nonempty (AssignmentFiber n) :=
  let ⟨k, hk⟩ := assignmentOccupation_surjective N n
  ⟨⟨k, hk⟩⟩

theorem mem_support_of_assignmentFiber {N : ℕ} {n : Occupation N} (k : AssignmentFiber n)
    (i : Fin N) : k.val i ∈ n.counts.support := by
  classical
  have h : (assignmentOccupation k.val).counts (k.val i) ≠ 0 := by
    rw [assignmentOccupation_count]
    have : Nonempty {j : Fin N // k.val j = k.val i} := ⟨⟨i, rfl⟩⟩
    exact Fintype.card_ne_zero
  rw [k.property] at h
  exact Finsupp.mem_support_iff.mpr h

instance {N : ℕ} (n : Occupation N) : Finite (AssignmentFiber n) := by
  let encode (k : AssignmentFiber n) : Fin N → ↑n.counts.support :=
    fun i ↦ ⟨k.val i, mem_support_of_assignmentFiber k i⟩
  refine Finite.of_injective encode (fun k l h ↦ Subtype.ext (funext fun i ↦ ?_))
  exact congrArg Subtype.val (congrFun h i)

noncomputable instance {N : ℕ} (n : Occupation N) : Fintype (AssignmentFiber n) :=
  Fintype.ofFinite _

/-- All labelled momenta partition into the finite occupation classes. -/
def assignmentEquivFibers (N : ℕ) :
    ModeAssignment N ≃ Σ n : Occupation N, AssignmentFiber n :=
  (Equiv.sigmaFiberEquiv (assignmentOccupation (N := N))).symm

end
end BoseEinstein

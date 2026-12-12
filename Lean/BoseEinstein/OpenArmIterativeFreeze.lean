import Mathlib.Data.Finset.Card

/-!
# Simultaneous freezing and its history

An initial pair conflict freezes both labels. A later conflict is tested
against the entire preceding frozen set. The data of the exterior pieces
are fixed parameters of the tests.
-/

namespace BoseEinstein

/-- The tests of the freezing procedure. Each later test depends on the
record of its candidate and on the recorded data of previously frozen
labels. The test remains true when more such labels are frozen. -/
structure OpenArmFreezeRules (I D : Type*) where
  initialBad : I → D → Prop
  close : I → D → I → D → Prop
  close_symm : ∀ {i x j y}, close i x j y → close j y i x
  laterBad : (I → D) → Finset I → I → D → Prop
  laterBad_congr : ∀ {d e F i x}, (∀ j ∈ F, d j = e j) →
    (laterBad d F i x ↔ laterBad e F i x)
  laterBad_mono : ∀ {d F G i x}, F ⊆ G → laterBad d F i x → laterBad d G i x

namespace OpenArmFreezeRules

variable {I D : Type*} [DecidableEq I] (R : OpenArmFreezeRules I D)

/-- Apply the individual and pair tests on the original eligible list. -/
noncomputable def initial (S : Finset I) (d : I → D) : Finset I := by
  classical
  exact S.filter (fun i ↦ R.initialBad i (d i) ∨
    ∃ j ∈ S, j ≠ i ∧ R.close i (d i) j (d j))

theorem mem_initial {S : Finset I} {d : I → D} {i : I} :
    i ∈ R.initial S d ↔ i ∈ S ∧
      (R.initialBad i (d i) ∨ ∃ j ∈ S, j ≠ i ∧ R.close i (d i) j (d j)) := by
  classical exact Finset.mem_filter

/-- Later tests use the frozen set as it stood before this round. -/
noncomputable def step (S : Finset I) (d : I → D) (F : Finset I) : Finset I := by
  classical exact F ∪ S.filter (fun i ↦ R.laterBad d F i (d i))

theorem mem_step {S F : Finset I} {d : I → D} {i : I} :
    i ∈ R.step S d F ↔ i ∈ F ∨ i ∈ S ∧ R.laterBad d F i (d i) := by
  classical simp [step]

/-- Round zero is the result of the simultaneous initial tests. -/
noncomputable def frozenAt (R : OpenArmFreezeRules I D) (S : Finset I) (d : I → D) :
    ℕ → Finset I
  | 0 => R.initial S d
  | n + 1 => R.step S d (frozenAt R S d n)

theorem frozenAt_subset (S : Finset I) (d : I → D) (n : ℕ) :
    R.frozenAt S d n ⊆ S := by
  induction n with
  | zero => exact fun _ hi ↦ (R.mem_initial.mp hi).1
  | succ n ih =>
      intro i hi
      rcases R.mem_step.mp hi with hi | hi
      · exact ih hi
      · exact hi.1

theorem frozenAt_mono (S : Finset I) (d : I → D) :
    Monotone (R.frozenAt S d) := by
  apply monotone_nat_of_le_succ
  intro n i hi
  exact R.mem_step.mpr (Or.inl hi)

private theorem stable_at_later_round (S : Finset I) (d : I → D) {n m : ℕ}
    (hn : R.frozenAt S d (n + 1) = R.frozenAt S d n) (hnm : n ≤ m) :
    R.frozenAt S d m = R.frozenAt S d n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
      change R.step S d (R.frozenAt S d m) = R.frozenAt S d n
      rw [ih]
      exact hn

/-- There are at most as many strict enlargements as eligible labels. -/
theorem frozenAt_stable (S : Finset I) (d : I → D) :
    R.frozenAt S d (S.card + 1) = R.frozenAt S d S.card := by
  by_contra h
  have hStrict (n : ℕ) (hn : n ≤ S.card) :
      (R.frozenAt S d n).card < (R.frozenAt S d (n + 1)).card := by
    have hSub := R.frozenAt_mono S d (Nat.le_succ n)
    by_contra hCard
    have hFixed := (Finset.eq_of_subset_of_card_le hSub (Nat.le_of_not_gt hCard)).symm
    exact h ((R.stable_at_later_round S d hFixed (hn.trans (Nat.le_succ _))).trans
      (R.stable_at_later_round S d hFixed hn).symm)
  have hLower (n : ℕ) (hn : n ≤ S.card + 1) : n ≤ (R.frozenAt S d n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hn)).trans_lt
          (hStrict n (Nat.le_of_succ_le_succ hn)))
  have hUpper := Finset.card_le_card (R.frozenAt_subset S d (S.card + 1))
  exact (Nat.not_succ_le_self _) ((hLower _ le_rfl).trans hUpper)

/-- The final set, padded by constant rounds if stabilization is early. -/
noncomputable def final (S : Finset I) (d : I → D) : Finset I := R.frozenAt S d S.card

theorem frozenAt_eq_final (S : Finset I) (d : I → D) {n : ℕ} (hn : S.card ≤ n) :
    R.frozenAt S d n = R.final S d :=
  R.stable_at_later_round S d (R.frozenAt_stable S d) hn

theorem frozenAt_subset_final (S : Finset I) (d : I → D) (n : ℕ) :
    R.frozenAt S d n ⊆ R.final S d := by
  rcases le_total n S.card with hn | hn
  · exact R.frozenAt_mono S d hn
  · rw [R.frozenAt_eq_final S d hn]

/-- The full record agrees when the same labels freeze in every round
and the revealed data of all those labels agree. -/
def SameHistory (S : Finset I) (d e : I → D) : Prop :=
  (∀ n, R.frozenAt S e n = R.frozenAt S d n) ∧
    ∀ i ∈ R.final S d, e i = d i

/-- The tests that a surviving label must still pass. Its initial pair
test runs over the original eligible list, including the frozen labels. -/
def SurvivorsPass (S : Finset I) (F : Finset I) (d : I → D) : Prop :=
  ∀ i ∈ S, i ∉ F →
    ¬ R.initialBad i (d i) ∧
    (∀ j ∈ S, j ≠ i → ¬ R.close i (d i) j (d j)) ∧
    ¬ R.laterBad d F i (d i)

theorem survivorsPass_final (S : Finset I) (d : I → D) :
    R.SurvivorsPass S (R.final S d) d := by
  intro i hi hFree
  have hInitial : i ∉ R.initial S d :=
    fun h ↦ hFree (R.frozenAt_subset_final S d 0 h)
  refine ⟨fun h ↦ hInitial (R.mem_initial.mpr ⟨hi, Or.inl h⟩), ?_, ?_⟩
  · exact fun j hj hji hc ↦ hInitial (R.mem_initial.mpr ⟨hi, Or.inr ⟨j, hj, hji, hc⟩⟩)
  · intro h
    apply hFree
    rw [final, ← R.frozenAt_stable S d]
    exact R.mem_step.mpr (Or.inr ⟨hi, h⟩)

/-- If a label passes the initial tests and would pass the later tests
even with every other eligible label frozen, it survives every round. -/
theorem not_mem_final_of_pass (S : Finset I) (d : I → D) {i : I}
    (hInitial : i ∉ R.initial S d) (hLater : ¬ R.laterBad d (S.erase i) i (d i)) :
    i ∉ R.final S d := by
  suffices h : ∀ n, i ∉ R.frozenAt S d n by exact h S.card
  intro n
  induction n with
  | zero => exact hInitial
  | succ n ih =>
      intro hi
      rcases R.mem_step.mp hi with hi | ⟨_, hFail⟩
      · exact ih hi
      · have hSub : R.frozenAt S d n ⊆ S.erase i := by
          intro j hj
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ ih (h ▸ hj), R.frozenAt_subset S d n hj⟩
        exact hLater (R.laterBad_mono hSub hFail)

/-- Exact description of a history fiber. Surviving records are subject
to their initial tests and to the tests against the final frozen data.
The decisions for the already revealed labels reconstruct each round. -/
theorem sameHistory_iff (S : Finset I) (d e : I → D) :
    R.SameHistory S d e ↔
      (∀ i ∈ R.final S d, e i = d i) ∧ R.SurvivorsPass S (R.final S d) e := by
  constructor
  · rintro ⟨hRounds, hData⟩
    refine ⟨hData, ?_⟩
    rw [show R.final S d = R.final S e from (hRounds S.card).symm]
    exact R.survivorsPass_final S e
  · rintro ⟨hData, hPass⟩
    refine ⟨?_, hData⟩
    intro n
    induction n with
    | zero =>
        change R.initial S e = R.initial S d
        have hPair {c : I → D} {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i)
            (hc : R.close i (c i) j (c j)) : j ∈ R.initial S c :=
          R.mem_initial.mpr ⟨hj, Or.inr ⟨i, hi, Ne.symm hji, R.close_symm hc⟩⟩
        apply Finset.Subset.antisymm
        · intro i hi
          obtain ⟨hiS, hBad⟩ := R.mem_initial.mp hi
          have hiF : i ∈ R.final S d := by
            by_contra hf
            rcases hBad with h | ⟨j, hj, hji, hc⟩
            · exact (hPass i hiS hf).1 h
            · exact (hPass i hiS hf).2.1 j hj hji hc
          apply R.mem_initial.mpr
          refine ⟨hiS, ?_⟩
          rcases hBad with h | ⟨j, hj, hji, hc⟩
          · exact Or.inl (hData i hiF ▸ h)
          · have hjF : j ∈ R.final S d := by
              by_contra hf
              exact (hPass j hj hf).2.1 i hiS (Ne.symm hji) (R.close_symm hc)
            exact Or.inr ⟨j, hj, hji, hData i hiF ▸ hData j hjF ▸ hc⟩
        · intro i hi
          obtain ⟨hiS, hBad⟩ := R.mem_initial.mp hi
          have hiF := R.frozenAt_subset_final S d 0 hi
          apply R.mem_initial.mpr
          refine ⟨hiS, ?_⟩
          rcases hBad with h | ⟨j, hj, hji, hc⟩
          · exact Or.inl ((hData i hiF).symm ▸ h)
          · have hjF := R.frozenAt_subset_final S d 0 (hPair hiS hj hji hc)
            exact Or.inr ⟨j, hj, hji, (hData i hiF).symm ▸ (hData j hjF).symm ▸ hc⟩
    | succ n ih =>
        let F := R.frozenAt S d n
        change R.step S e (R.frozenAt S e n) = R.step S d F
        rw [ih]
        have hEarlier (j : I) (hj : j ∈ F) : e j = d j :=
          hData j (R.frozenAt_subset_final S d n hj)
        have hLater (i : I) (x : D) : R.laterBad e F i x ↔ R.laterBad d F i x :=
          R.laterBad_congr hEarlier
        apply Finset.Subset.antisymm
        · intro i hi
          apply R.mem_step.mpr
          rcases R.mem_step.mp hi with hi | ⟨hiS, hBad⟩
          · exact Or.inl hi
          · have hiF : i ∈ R.final S d := by
              by_contra hf
              exact (hPass i hiS hf).2.2
                (R.laterBad_mono (R.frozenAt_subset_final S d n) hBad)
            exact Or.inr ⟨hiS, hData i hiF ▸ (hLater i (e i)).mp hBad⟩
        · intro i hi
          apply R.mem_step.mpr
          rcases R.mem_step.mp hi with hi | ⟨hiS, hBad⟩
          · exact Or.inl hi
          · have hiF := R.frozenAt_subset_final S d (n + 1) hi
            exact Or.inr ⟨hiS, (hData i hiF).symm ▸ (hLater i (d i)).mpr hBad⟩

end OpenArmFreezeRules
end BoseEinstein

import BoseEinstein.CanonicalColdGramBathMarginals

/-! # Exhaustive component alternatives and their physical lengths -/

namespace BoseEinstein.MarkedSegment

noncomputable section

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

theorem exists_ring_closedComponent [Finite ι] (c : M.Components)
    (hc : ¬ ∃ x, M.componentOf x = c ∧ M.next x = none) :
    ∃ (x : ι) (n : ℕ), M.componentOf x = c ∧
      M.orbit (n + 1) x = some x ∧ (∀ d, 0 < d → M.orbit d x = some x → n + 1 ≤ d) := by
  induction c using Quotient.inductionOn with
  | _ x =>
    rcases M.exists_ring_or_string x with hRing | ⟨i, j, first, last, hfirst, hlast, hi, hj⟩
    · obtain ⟨p, hp, hOrbit, hmin, _⟩ := M.exists_ring_period_eq_card_component hRing
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      exact ⟨x, n, rfl, hOrbit, hmin⟩
    · exact (hc ⟨last, (Quotient.sound (Or.inl ⟨j, hj⟩) : M.componentOf x = M.componentOf last).symm,
        hlast⟩).elim

end PartialMatching

private theorem marked_of_outgoing {m k : ℕ} (e : Fin k ↪ Fin (m + k)) {x y : Fin (m + k)}
    (h : (coldAdjointEmbeddingMatching m k e).next x = some y) :
    ∃ i : Fin k, Fin.natAdd m i = x := by
  revert h
  refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) x
  · rw [coldAdjointEmbeddingMatching_bath]
    intro h
    cases h
  · exact fun _ ↦ ⟨i, rfl⟩

/-- The actual number of edges on any open chain is at most the number
of added labels. The proof identifies every nonterminal vertex with a
different marked label. -/
theorem coldAdjointEmbedding_string_length_le {m k n : ℕ} (e : Fin k ↪ Fin (m + k))
    {first last : Fin (m + k)}
    (hfirst : ∀ a, (coldAdjointEmbeddingMatching m k e).next a ≠ some first)
    (hlast : (coldAdjointEmbeddingMatching m k e).next last = none)
    (hpath : (coldAdjointEmbeddingMatching m k e).orbit n first = some last) :
    n ≤ k := by
  let M := coldAdjointEmbeddingMatching m k e
  let E := M.stringComponentEquiv hfirst hlast hpath
  have hMap (i : Fin n) : ∃ j : Fin k, Fin.natAdd m j = (E i.castSucc).val :=
    marked_of_outgoing e (M.stringComponentEquiv_edge hfirst hlast hpath i)
  choose f hf using hMap
  have hInject : Function.Injective f := by
    intro i j hij
    apply Fin.castSucc_injective
    apply E.injective
    exact Subtype.ext ((hf i).symm.trans (hij ▸ hf j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInject

/-- The actual period of a ring counts distinct marked vertices. -/
theorem coldAdjointEmbedding_ring_length_le {m k n : ℕ} (e : Fin k ↪ Fin (m + k))
    {root : Fin (m + k)} (hpath : (coldAdjointEmbeddingMatching m k e).orbit (n + 1) root = some root)
    (hmin : ∀ d, 0 < d → (coldAdjointEmbeddingMatching m k e).orbit d root = some root → n + 1 ≤ d) :
    n + 1 ≤ k := by
  let M := coldAdjointEmbeddingMatching m k e
  let E := M.ringComponentEquiv (Nat.zero_lt_succ _) hpath hmin
  have hMap (i : Fin (n + 1)) : ∃ j : Fin k, Fin.natAdd m j = (E i).val :=
    marked_of_outgoing e (M.ringComponentEquiv_edge hpath hmin i)
  choose f hf using hMap
  have hInject : Function.Injective f := by
    intro i j hij
    apply E.injective
    exact Subtype.ext ((hf i).symm.trans (hij ▸ hf j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInject

private def coldAdjointEmbedding_outgoingEquiv (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Fin k ≃ {x : Fin (m + k) // (coldAdjointEmbeddingMatching m k e).next x ≠ none} := by
  let M := coldAdjointEmbeddingMatching m k e
  let f (i : Fin k) : {x : Fin (m + k) // M.next x ≠ none} := ⟨Fin.natAdd m i, by
    rw [coldAdjointEmbeddingMatching_mark]
    intro h
    cases h⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.natAdd_injective k m (congrArg Subtype.val hij)
  · rintro ⟨x, hx⟩
    revert hx
    refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) x
    · intro hx
      exact (hx (coldAdjointEmbeddingMatching_bath m k e j)).elim
    · intro h
      exact ⟨i, rfl⟩

/-- Counting each outgoing edge in its vertex component counts the
original insertion degree exactly. -/
theorem coldAdjointEmbedding_sum_componentEdgeCount (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    let M := coldAdjointEmbeddingMatching m k e
    (by
      classical
      letI := Fintype.ofFinite M.Components
      exact ∑ c : M.Components, Fintype.card {i : M.ComponentVertices c // M.next i.val ≠ none}) = k := by
  classical
  intro M
  let := Fintype.ofFinite M.Components
  let V := {x : Fin (m + k) // M.next x ≠ none}
  let E : (Σ c : M.Components, {i : M.ComponentVertices c // M.next i.val ≠ none}) ≃ V :=
    { toFun := fun x ↦ ⟨x.2.val.val, x.2.property⟩
      invFun := fun x ↦ ⟨M.componentOf x.val, ⟨⟨x.val, rfl⟩, x.property⟩⟩
      left_inv := by
        rintro ⟨c, ⟨⟨i, hi⟩, hj⟩⟩
        subst c
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_sigma, Fintype.card_congr E,
    ← Fintype.card_congr (coldAdjointEmbedding_outgoingEquiv m k e), Fintype.card_fin]

end
end BoseEinstein.MarkedSegment

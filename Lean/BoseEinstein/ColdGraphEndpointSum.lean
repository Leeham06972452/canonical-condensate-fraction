import BoseEinstein.CanonicalColdAdjointBathComponents
import Mathlib.Data.Fintype.CardEmbedding

/-! # Ordered string slots of a cold Gram graph

The terminal bath label identifies each open component. Every other vertex
in that component is a marked label and occupies one slot in the string.
-/

namespace BoseEinstein.MarkedSegment

noncomputable section

namespace PartialMatching

variable {ι : Type*} [Finite ι] (M : PartialMatching ι)

theorem exists_orbit_openComponent_slot (c : M.OpenComponents) :
    ∃ n, M.orbit n (M.openComponentFirst c).val = some (M.openComponentLast c).val := by
  have h : M.SameComponent (M.openComponentFirst c).val (M.openComponentLast c).val :=
    Quotient.exact ((M.openComponentFirst c).property.trans (M.openComponentLast c).property.symm)
  rcases h with h | h
  · exact h
  · obtain ⟨n, hn⟩ := h
    cases n with
    | zero => exact ⟨0, congrArg some (Option.some.inj hn).symm⟩
    | succ n =>
      have h₁ : M.orbit 1 (M.openComponentLast c).val = none := by
        rw [show 1 = 0 + 1 from rfl, M.orbit_succ, M.orbit_zero, M.advance_some,
          M.openComponentLast_terminal]
      rw [show n + 1 = 1 + n from Nat.add_comm n 1, M.orbit_add_of_none h₁] at hn
      cases hn

/-- The number of edges in an open component, including zero for an isolated bath label. -/
def openComponentLength (c : M.OpenComponents) : ℕ :=
  Classical.choose (M.exists_orbit_openComponent_slot c)

theorem orbit_openComponent (c : M.OpenComponents) :
    M.orbit (M.openComponentLength c) (M.openComponentFirst c).val =
      some (M.openComponentLast c).val :=
  Classical.choose_spec (M.exists_orbit_openComponent_slot c)

/-- The traversal order ends at the terminal bath label. -/
def openComponentOrder (c : M.OpenComponents) :
    Fin (M.openComponentLength c + 1) ≃ M.ComponentVertices c.val :=
  (M.stringComponentEquiv (M.openComponentFirst_initial c) (M.openComponentLast_terminal c)
    (M.orbit_openComponent c)).trans
    (Equiv.subtypeEquivRight fun x ↦ by
      exact ⟨fun h ↦ (Quotient.sound h).symm.trans (M.openComponentFirst c).property,
        fun h ↦ Quotient.exact ((M.openComponentFirst c).property.trans h.symm)⟩)

theorem openComponentOrder_first (c : M.OpenComponents) :
    M.openComponentOrder c 0 = M.openComponentFirst c := by
  apply Subtype.ext
  change M.orbitVertex _ 0 = _
  rfl

theorem openComponentOrder_last (c : M.OpenComponents) :
    M.openComponentOrder c (Fin.last _) = M.openComponentLast c := by
  apply Subtype.ext
  change M.orbitVertex _ (M.openComponentLength c) = _
  rw [orbitVertex, M.orbit_openComponent, Option.getD_some]

theorem openComponentOrder_next (c : M.OpenComponents) (i : Fin (M.openComponentLength c)) :
    M.next (M.openComponentOrder c i.castSucc).val = some (M.openComponentOrder c i.succ).val :=
  M.stringComponentEquiv_edge (M.openComponentFirst_initial c) (M.openComponentLast_terminal c)
    (M.orbit_openComponent c) i

end PartialMatching

variable {m k : ℕ} (e : Fin k ↪ Fin (m + k))

/-- A marked label is in an open component exactly when the component
contains one of the original bath labels. -/
def coldGraphOpenMark (i : Fin k) : Prop :=
  ∃ j : Fin m, (coldAdjointEmbeddingMatching m k e).componentOf (Fin.natAdd m i) =
    (coldAdjointEmbeddingMatching m k e).componentOf (Fin.castAdd k j)

/-- Number of added edges in the string ending at the specified bath label. -/
def coldGraphStringLength (j : Fin m) : ℕ :=
  (coldAdjointEmbeddingMatching m k e).openComponentLength (coldAdjointLeftBathComponents m k e j)

private theorem exists_coldGraphStringMark (j : Fin m) (i : Fin (coldGraphStringLength e j)) :
    ∃ l : Fin k, Fin.natAdd m l =
      ((coldAdjointEmbeddingMatching m k e).openComponentOrder
        (coldAdjointLeftBathComponents m k e j) i.castSucc).val := by
  let M := coldAdjointEmbeddingMatching m k e
  let c := coldAdjointLeftBathComponents m k e j
  let x := (M.openComponentOrder c i.castSucc).val
  have h := M.openComponentOrder_next c i
  change M.next x = _ at h
  change ∃ l : Fin k, Fin.natAdd m l = x
  revert h
  refine Fin.addCases (m := m) (n := k) (fun l ↦ ?_) (fun l ↦ ?_) x
  · simp only [M, coldAdjointEmbeddingMatching_bath, reduceCtorEq, false_implies]
  · exact fun _ ↦ ⟨l, rfl⟩

/-- Every nonterminal slot in a physical string is a marked coordinate. -/
def coldGraphStringMark (j : Fin m) (i : Fin (coldGraphStringLength e j)) : Fin k :=
  Classical.choose (exists_coldGraphStringMark e j i)

theorem coldGraphStringMark_vertex (j : Fin m) (i : Fin (coldGraphStringLength e j)) :
    Fin.natAdd m (coldGraphStringMark e j i) =
      ((coldAdjointEmbeddingMatching m k e).openComponentOrder
        (coldAdjointLeftBathComponents m k e j) i.castSucc).val :=
  Classical.choose_spec (exists_coldGraphStringMark e j i)

/-- Open marked labels are in bijection with the ordered slots of all
strings indexed by their terminal physical bath labels. -/
def coldGraphStringSlots : (Σ j : Fin m, Fin (coldGraphStringLength e j)) ≃
    {i : Fin k // coldGraphOpenMark e i} := by
  let M := coldAdjointEmbeddingMatching m k e
  let C := coldAdjointLeftBathComponents m k e
  let f (p : Σ j : Fin m, Fin (coldGraphStringLength e j)) : {i : Fin k // coldGraphOpenMark e i} :=
    ⟨coldGraphStringMark e p.1 p.2, ⟨p.1, by
      rw [coldGraphStringMark_vertex]
      exact (M.openComponentOrder (C p.1) p.2.castSucc).property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have hv := congrArg (fun t : {i : Fin k // coldGraphOpenMark e i} ↦ Fin.natAdd m t.val) h
    change Fin.natAdd m (coldGraphStringMark e j i) = Fin.natAdd m (coldGraphStringMark e j' i') at hv
    rw [coldGraphStringMark_vertex, coldGraphStringMark_vertex] at hv
    have hc : C j = C j' := Subtype.ext
      ((M.openComponentOrder (C j) i.castSucc).property.symm.trans
        ((congrArg M.componentOf hv).trans (M.openComponentOrder (C j') i'.castSucc).property))
    have hj := C.injective hc
    subst j'
    have hi := (M.openComponentOrder (C j)).injective (Subtype.ext hv)
    exact congrArg (Sigma.mk j) (Fin.castSucc_injective _ hi)
  · rintro ⟨i, j, hj⟩
    let y : M.ComponentVertices (C j).val := ⟨Fin.natAdd m i, hj⟩
    obtain ⟨p, hp⟩ := (M.openComponentOrder (C j)).surjective y
    revert hp
    refine Fin.lastCases (fun h ↦ ?_) (fun q h ↦ ?_) p
    · rw [M.openComponentOrder_last] at h
      have he := (coldAdjointLeftBathComponents_endpoint m k e j).symm.trans (congrArg Subtype.val h)
      change Fin.castAdd k j = Fin.natAdd m i at he
      have hm : (Fin.castAdd k j).val < m := j.isLt
      have hi : m ≤ (Fin.natAdd m i).val := Nat.le_add_right _ _
      rw [he] at hm
      omega
    · refine ⟨⟨j, q⟩, Subtype.ext ?_⟩
      change coldGraphStringMark e j q = i
      apply Fin.natAdd_injective k m
      exact (coldGraphStringMark_vertex e j q).trans (congrArg Subtype.val h)

/-- The unmatched initial bath array and the terminal bath array are
matched by the open components. -/
def coldGraphEndpointPermutation : Equiv.Perm (Fin m) :=
  (coldAdjointRightBathComponents m k e).trans (coldAdjointLeftBathComponents m k e).symm

theorem coldGraphEndpointPermutation_apply (j : Fin m) :
    ((coldAdjointEmbeddingMatching m k e).openComponentOrder
      (coldAdjointLeftBathComponents m k e (coldGraphEndpointPermutation e j)) 0).val =
      coldMarkedEmbeddingCompletion m k e (Fin.castAdd k j) := by
  rw [PartialMatching.openComponentOrder_first]
  let M := coldAdjointEmbeddingMatching m k e
  let L := coldAdjointLeftBathComponents m k e
  let R := coldAdjointRightBathComponents m k e
  exact (congrArg (fun c ↦ (M.openComponentFirst c).val) (L.apply_symm_apply (R j))).trans
    (coldAdjointRightBathComponents_endpoint m k e j)

private theorem exists_coldGraphClosedNext {i : Fin k} (hi : ¬ coldGraphOpenMark e i) :
    ∃ l : Fin k, Fin.natAdd m l = e i ∧ ¬ coldGraphOpenMark e l := by
  let M := coldAdjointEmbeddingMatching m k e
  have hEdge : M.componentOf (Fin.natAdd m i) = M.componentOf (e i) :=
    M.componentOf_eq_of_next (coldAdjointEmbeddingMatching_mark m k e i)
  revert hEdge
  generalize e i = x
  refine Fin.addCases (m := m) (n := k) (fun j h ↦ ?_) (fun l h ↦ ?_) x
  · exact (hi ⟨j, h⟩).elim
  · exact ⟨l, rfl, fun ⟨j, hj⟩ ↦ hi ⟨j, h.trans hj⟩⟩

/-- Restrict the actual Gram embedding to the marks in closed components.
The restriction is a permutation of those marks, with fixed points allowed. -/
def coldGraphClosedPermutation : Equiv.Perm {i : Fin k // ¬ coldGraphOpenMark e i} := by
  let f (i : {i : Fin k // ¬ coldGraphOpenMark e i}) : {i : Fin k // ¬ coldGraphOpenMark e i} :=
    ⟨Classical.choose (exists_coldGraphClosedNext e i.property),
      (Classical.choose_spec (exists_coldGraphClosedNext e i.property)).2⟩
  have h (i) : Fin.natAdd m (f i).val = e i.val :=
    (Classical.choose_spec (exists_coldGraphClosedNext e i.property)).1
  have hf : Function.Injective f := by
    intro u v hv
    exact Subtype.ext (e.injective ((h u).symm.trans ((congrArg (fun w ↦ Fin.natAdd m w.val) hv).trans (h v))))
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

theorem coldGraphClosedPermutation_apply (i : {i : Fin k // ¬ coldGraphOpenMark e i}) :
    Fin.natAdd m (coldGraphClosedPermutation e i).val = e i.val :=
  (Classical.choose_spec (exists_coldGraphClosedNext e i.property)).1

/-- The string slots and the closed marks partition all marked labels. -/
def coldGraphMarkCoordinates :
    ((Σ j : Fin m, Fin (coldGraphStringLength e j)) ⊕ {i : Fin k // ¬ coldGraphOpenMark e i}) ≃ Fin k := by
  classical
  exact (Equiv.sumCongr (coldGraphStringSlots e) (Equiv.refl _)).trans (Equiv.sumCompl (coldGraphOpenMark e))

/-- In the actual degree-`k` graph the sum of the string lengths plus the
number of marks in the closed permutation is exactly `k`. -/
theorem coldGraphStringLength_sum_add_closed_card :
    (∑ j : Fin m, coldGraphStringLength e j) + Nat.card {i : Fin k // ¬ coldGraphOpenMark e i} = k := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using
    Nat.card_congr (coldGraphMarkCoordinates e)

/-- Reading the next vertex of a string either advances to the next
marked slot or ends at the bath label that indexes the string. -/
theorem coldGraphStringMark_image (j : Fin m) (i : Fin (coldGraphStringLength e j)) :
    e (coldGraphStringMark e j i) =
      if h : i.val + 1 < coldGraphStringLength e j then
        Fin.natAdd m (coldGraphStringMark e j ⟨i.val + 1, h⟩)
      else Fin.castAdd k j := by
  let M := coldAdjointEmbeddingMatching m k e
  let c := coldAdjointLeftBathComponents m k e j
  have hStep : e (coldGraphStringMark e j i) = (M.openComponentOrder c i.succ).val := by
    refine Option.some.inj ((coldAdjointEmbeddingMatching_mark m k e _).symm.trans ?_)
    exact (congrArg M.next (coldGraphStringMark_vertex e j i)).trans (M.openComponentOrder_next c i)
  by_cases h : i.val + 1 < coldGraphStringLength e j
  · rw [dite_eq_left h]
    exact hStep.trans ((congrArg (fun p ↦ (M.openComponentOrder c p).val)
      (show i.succ = (⟨i.val + 1, h⟩ : Fin (coldGraphStringLength e j)).castSucc from rfl)).trans
      (coldGraphStringMark_vertex e j ⟨i.val + 1, h⟩).symm)
  · rw [dite_eq_right h]
    have he : i.succ = Fin.last (coldGraphStringLength e j) := Fin.ext (by
      change i.val + 1 = coldGraphStringLength e j
      have hi := i.isLt
      omega)
    exact hStep.trans ((congrArg (fun p ↦ (M.openComponentOrder c p).val) he).trans
      ((congrArg Subtype.val (M.openComponentOrder_last c)).trans
        (coldAdjointLeftBathComponents_endpoint m k e j)))

/-- The number of ways to fill the ordered string slots with distinct
marked labels. The falling factorial leaves the closed labels unassigned. -/
theorem coldGraphStringSlotAssignments_card (l : Fin m → ℕ) :
    Fintype.card ((Σ j : Fin m, Fin (l j)) ↪ Fin k) =
      k.descFactorial (∑ j : Fin m, l j) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- With the ordered string slots fixed, every full labeling is a
numbering of the closed marks. -/
def coldGraphLabelings (r : ℕ) :=
  {f : ((Σ j : Fin m, Fin (coldGraphStringLength e j)) ⊕ Fin r) ≃ Fin k //
    ∀ p, f (Sum.inl p) = (coldGraphStringSlots e p).val}

/-- A numbering of the closed marks completes the same actual string
slots uniquely. -/
def coldGraphLabelingsEquiv (r : ℕ) :
    coldGraphLabelings e r ≃ (Fin r ≃ {i : Fin k // ¬ coldGraphOpenMark e i}) := by
  classical
  let O := coldGraphStringSlots e
  let C := coldGraphMarkCoordinates e
  let g (f : coldGraphLabelings e r) (j : Fin r) : {i : Fin k // ¬ coldGraphOpenMark e i} :=
    ⟨f.val (Sum.inr j), fun h ↦ by
      obtain ⟨p, hp⟩ := O.surjective ⟨f.val (Sum.inr j), h⟩
      have hF : f.val (Sum.inl p) = f.val (Sum.inr j) :=
        (f.property p).trans (congrArg Subtype.val hp)
      have hEq := f.val.injective hF
      cases hEq⟩
  have hC₁ (p : Σ j : Fin m, Fin (coldGraphStringLength e j)) :
      C (Sum.inl p) = (O p).val := rfl
  have hC₂ (i : {i : Fin k // ¬ coldGraphOpenMark e i}) : C (Sum.inr i) = i.val := rfl
  refine
    { toFun := fun f ↦ Equiv.ofBijective (g f) ⟨?_, ?_⟩
      invFun := fun u ↦ ⟨(Equiv.sumCongr (Equiv.refl _) u).trans C, hC₁⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i j h
    exact Sum.inr.inj (f.val.injective (congrArg Subtype.val h))
  · intro i
    obtain ⟨p | j, hp⟩ := f.val.surjective i.val
    · have h : coldGraphOpenMark e (O p).val := (O p).property
      exact (i.property (((f.property p).symm.trans hp) ▸ h)).elim
    · exact ⟨j, Subtype.ext hp⟩
  · intro f
    apply Subtype.ext
    apply Equiv.ext
    intro p
    cases p with
    | inl p => exact (hC₁ p).trans (f.property p).symm
    | inr j => exact hC₂ (g f j)
  · intro u
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact hC₂ (u j)

/-- For a graph with `r` closed labels, exactly `r!` full numberings
record the same ordered open slots. -/
theorem coldGraphLabelings_card (r : ℕ)
    (hr : Nat.card {i : Fin k // ¬ coldGraphOpenMark e i} = r) :
    Nat.card (coldGraphLabelings e r) = r.factorial := by
  classical
  let u : (Fin r) ≃ {i : Fin k // ¬ coldGraphOpenMark e i} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hr.symm)
  let E : (Fin r ≃ {i : Fin k // ¬ coldGraphOpenMark e i}) ≃ Equiv.Perm (Fin r) :=
    ⟨fun v ↦ v.trans u.symm, fun v ↦ v.trans u,
      fun v ↦ by ext j; simp, fun v ↦ by ext j; simp⟩
  rw [Nat.card_congr ((coldGraphLabelingsEquiv e r).trans E), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end
end BoseEinstein.MarkedSegment

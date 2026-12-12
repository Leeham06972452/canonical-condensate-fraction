import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Regrouping marked particles by their lists

The least mark in each nonempty fiber provides its representative. This
orders the selected lists independently of their labels in the original
configuration and prevents overcounting assignments.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι]

/-- A partition of the marks, encoded by the least element of each class. -/
@[ext] structure ScatteringTrialMarkShape (ι : Type*) [LinearOrder ι] where
  representative : ι → ι
  idempotent : ∀ i, representative (representative i) = representative i
  representative_le : ∀ i, representative i ≤ i

namespace ScatteringTrialMarkShape

instance : Finite (ScatteringTrialMarkShape ι) :=
  Finite.of_injective representative (fun _ _ h ↦ ScatteringTrialMarkShape.ext h)

instance : Fintype (ScatteringTrialMarkShape ι) := Fintype.ofFinite _

/-- The representative marks, one for each selected list. -/
abbrev Representatives (s : ScatteringTrialMarkShape ι) := {i : ι // s.representative i = i}

/-- The number of selected lists in this shape. -/
def listCount (s : ScatteringTrialMarkShape ι) : ℕ := Fintype.card s.Representatives

theorem listCount_le (s : ScatteringTrialMarkShape ι) : s.listCount ≤ Fintype.card ι :=
  Fintype.card_le_of_injective (fun i : s.Representatives ↦ i.val) Subtype.val_injective

/-- The index of the list occupied by a mark within the ordered selection. -/
def listIndex (s : ScatteringTrialMarkShape ι) (i : ι) : Fin s.listCount :=
  Fintype.equivFin s.Representatives ⟨s.representative i, s.idempotent i⟩

theorem listIndex_surjective (s : ScatteringTrialMarkShape ι) : Function.Surjective s.listIndex := by
  intro j
  let i := (Fintype.equivFin s.Representatives).symm j
  refine ⟨i.val, ?_⟩
  have hi : (⟨s.representative i.val, s.idempotent i.val⟩ : s.Representatives) = i := Subtype.ext i.property
  unfold listIndex
  rw [hi]
  exact (Fintype.equivFin s.Representatives).apply_symm_apply j

theorem listIndex_eq_iff (s : ScatteringTrialMarkShape ι) (i j : ι) :
    s.listIndex i = s.listIndex j ↔ s.representative i = s.representative j :=
  ⟨fun h ↦ congrArg Subtype.val ((Fintype.equivFin s.Representatives).injective h),
    fun h ↦ congrArg (Fintype.equivFin s.Representatives) (Subtype.ext h)⟩

omit [Fintype ι] in
private theorem eq_of_fibers_eq {s t : ScatteringTrialMarkShape ι}
    (h : ∀ i j, s.representative i = s.representative j ↔ t.representative i = t.representative j) : s = t := by
  apply ScatteringTrialMarkShape.ext
  funext i
  apply le_antisymm
  · have hst := (h (t.representative i) i).mpr (t.idempotent i)
    simpa only [hst] using s.representative_le (t.representative i)
  · have hts := (h (s.representative i) i).mp (s.idempotent i)
    simpa only [hts] using t.representative_le (s.representative i)

private def fiber (a : ι → κ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j ↦ a j = a i)

omit [LinearOrder ι] in
private theorem mem_fiber {a : ι → κ} {i j : ι} : j ∈ fiber a i ↔ a j = a i := by
  classical
  simp [fiber]

private def least (a : ι → κ) (i : ι) : ι :=
  (fiber a i).min' ⟨i, mem_fiber.mpr rfl⟩

private theorem least_mem (a : ι → κ) (i : ι) : least a i ∈ fiber a i :=
  Finset.min'_mem _ _

private theorem least_le {a : ι → κ} {i j : ι} (h : a j = a i) : least a i ≤ j :=
  Finset.min'_le _ _ (mem_fiber.mpr h)

private theorem least_eq_iff (a : ι → κ) (i j : ι) : least a i = least a j ↔ a i = a j := by
  have hi := mem_fiber.mp (least_mem a i)
  have hj := mem_fiber.mp (least_mem a j)
  constructor
  · intro h
    exact hi.symm.trans ((congrArg a h).trans hj)
  · intro h
    exact le_antisymm (least_le (hj.trans h.symm)) (least_le (hi.trans h))

private def ofAssignment (a : ι → κ) : ScatteringTrialMarkShape ι where
  representative := least a
  idempotent i := (least_eq_iff a _ _).mpr (mem_fiber.mp (least_mem a i))
  representative_le _ := least_le rfl

/-- An ordered selection of lists and a shape determine the assignment of
each mark to its original list label. -/
def assignment (p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) : ι → κ :=
  fun i ↦ p.2 (p.1.listIndex i)

theorem assignment_mem_range (p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) (i : ι) :
    assignment p i ∈ Set.range p.2 := ⟨p.1.listIndex i, rfl⟩

theorem assignment_bijective : Function.Bijective (assignment (ι := ι) (κ := κ)) := by
  constructor
  · rintro ⟨s, e⟩ ⟨t, d⟩ h
    have hShape : s = t := by
      apply eq_of_fibers_eq
      intro i j
      have hi := congrFun h i
      have hj := congrFun h j
      change e (s.listIndex i) = d (t.listIndex i) at hi
      change e (s.listIndex j) = d (t.listIndex j) at hj
      rw [← listIndex_eq_iff, ← listIndex_eq_iff, ← e.injective.eq_iff, ← d.injective.eq_iff, hi, hj]
    subst t
    have hEmb : e = d := by
      ext j
      obtain ⟨i, rfl⟩ := s.listIndex_surjective j
      exact congrFun h i
    subst d
    rfl
  · intro a
    let s := ofAssignment a
    let rootEmbedding : s.Representatives ↪ κ :=
      { toFun := fun i ↦ a i.val
        inj' := fun i j h ↦ Subtype.ext (by
          have hij := (least_eq_iff a i.val j.val).mpr h
          exact i.property.symm.trans (hij.trans j.property)) }
    let e := (Fintype.equivFin s.Representatives).symm.toEmbedding.trans rootEmbedding
    refine ⟨⟨s, e⟩, ?_⟩
    funext i
    change a ((Fintype.equivFin s.Representatives).symm (s.listIndex i)).val = a i
    have hIndex : (Fintype.equivFin s.Representatives).symm (s.listIndex i) =
        (⟨s.representative i, s.idempotent i⟩ : s.Representatives) :=
      (Fintype.equivFin s.Representatives).symm_apply_apply _
    rw [hIndex]
    exact mem_fiber.mp (least_mem a i)

/-- An assignment uniquely regroups into a mark shape and an ordered
selection of its distinct occupied lists. -/
def assignmentEquiv : (Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) ≃ (ι → κ) :=
  Equiv.ofBijective assignment assignment_bijective

/-- The slots of the marks within the selected lists. The injectivity
condition requires distinct slots whenever marks occupy the same list. -/
abbrev Slots (slot : κ → Type*) (p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) :=
  {u : ∀ i : ι, slot (assignment p i) // Function.Injective (fun i ↦ (⟨assignment p i, u i⟩ : Σ j, slot j))}

/-- An ordered tuple of distinct particles obtained from a shape, an
ordered list selection, and its slot choices. -/
def markedTuple (slot : κ → Type*)
    (p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) (u : Slots slot p) : ι ↪ (Σ j, slot j) :=
  ⟨fun i ↦ ⟨assignment p i, u.val i⟩, u.property⟩

/-- Every ordered tuple of distinct particles has a unique representation
by its mark shape, the ordered selected lists, and the slots within them. -/
def markedTupleEquiv (slot : κ → Type*) :
    (Σ p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ, Slots slot p) ≃ (ι ↪ (Σ j, slot j)) := by
  refine Equiv.ofBijective (fun p ↦ markedTuple slot p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨p, u⟩ ⟨q, v⟩ h
    have hAt (i : ι) : markedTuple slot p u i = markedTuple slot q v i :=
      congrArg (fun e : ι ↪ (Σ j, slot j) ↦ e i) h
    have hpq : p = q := assignment_bijective.injective (funext (fun i ↦ congrArg Sigma.fst (hAt i)))
    subst q
    have huv : u = v := Subtype.ext (funext (fun i ↦ (Sigma.mk.inj_iff.mp (hAt i)).2.eq))
    subst v
    rfl
  · intro φ
    let labels (i : ι) := (φ i).1
    obtain ⟨p, hp⟩ := assignment_bijective.surjective labels
    let u (i : ι) : slot (assignment p i) := cast (congrArg slot (congrFun hp i).symm) (φ i).2
    have hAt (i : ι) : (⟨assignment p i, u i⟩ : Σ j, slot j) = φ i :=
      Sigma.ext (congrFun hp i) (cast_heq _ _)
    have hu : Function.Injective (fun i ↦ (⟨assignment p i, u i⟩ : Σ j, slot j)) :=
      fun i j h ↦ φ.injective ((hAt i).symm.trans (h.trans (hAt j)))
    refine ⟨⟨p, ⟨u, hu⟩⟩, ?_⟩
    apply Function.Embedding.ext
    intro i
    exact hAt i

/-- Slot choices indexed only by the selected lists, before embedding
those lists into the full configuration. -/
abbrev LocalSlots (s : ScatteringTrialMarkShape ι) (slot : Fin s.listCount → Type*) :=
  {u : ∀ i : ι, slot (s.listIndex i) // Function.Injective (fun i ↦ (⟨s.listIndex i, u i⟩ : Σ j, slot j))}

private def selectedSlotEmbedding (slot : κ → Type*) {k : ℕ} (e : Fin k ↪ κ) :
    (Σ j : Fin k, slot (e j)) ↪ (Σ j, slot j) := by
  refine ⟨fun p ↦ ⟨e p.1, p.2⟩, ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hij : i = j := e.injective (congrArg Sigma.fst h)
  subst j
  exact congrArg (fun w : slot (e i) ↦ (⟨i, w⟩ : Σ j : Fin k, slot (e j))) ((Sigma.mk.inj_iff.mp h).2.eq)

/-- The occupied slots can be read in the selected lists alone. -/
def slotsEquivLocal (slot : κ → Type*) (p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ) :
    Slots slot p ≃ LocalSlots p.1 (slot ∘ p.2) :=
  { toFun := fun u ↦ ⟨u.val, fun _ _ h ↦ u.property (congrArg (selectedSlotEmbedding slot p.2) h)⟩
    invFun := fun u ↦ ⟨u.val, fun _ _ h ↦ u.property ((selectedSlotEmbedding slot p.2).injective h)⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl }

/-- Regroup ordered distinct particle tuples into a shape, an ordered
selection of lists, and slot choices depending only on that selection. -/
def markedTupleLocalEquiv (slot : κ → Type*) :
    (Σ p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ, LocalSlots p.1 (slot ∘ p.2)) ≃
      (ι ↪ (Σ j, slot j)) :=
  (Equiv.sigmaCongrRight fun p ↦ (slotsEquivLocal slot p).symm).trans (markedTupleEquiv slot)

instance localSlotsFintype (s : ScatteringTrialMarkShape ι) (slot : Fin s.listCount → Type*) [∀ j, Fintype (slot j)] :
    Fintype (LocalSlots s slot) := Fintype.ofFinite _

instance (s : ScatteringTrialMarkShape ι) (slot : κ → Type*) (e : Fin s.listCount ↪ κ)
    [∀ j, Fintype (slot j)] : Fintype (LocalSlots s (slot ∘ e)) :=
  @localSlotsFintype _ _ _ s (slot ∘ e) (fun j ↦ inferInstanceAs (Fintype (slot (e j))))

/-- The corresponding identity for sums of ordered particle marks. -/
theorem sum_markedTuples_eq {M : Type*} [AddCommMonoid M] [Fintype κ] [DecidableEq κ]
    (slot : κ → Type*) [∀ j, Fintype (slot j)] [∀ j, DecidableEq (slot j)]
    (cost : (ι ↪ (Σ j, slot j)) → M) :
    (∑ q, cost q) =
      ∑ p : Σ s : ScatteringTrialMarkShape ι, Fin s.listCount ↪ κ,
        ∑ u : LocalSlots p.1 (slot ∘ p.2), cost (markedTupleLocalEquiv slot ⟨p, u⟩) := by
  exact (Equiv.sum_comp (markedTupleLocalEquiv slot) cost).symm.trans
    (Fintype.sum_sigma (fun p ↦ cost (markedTupleLocalEquiv slot p)))

end ScatteringTrialMarkShape

end
end BoseEinstein

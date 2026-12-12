import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The label partition for deletion transport

Two selected supports give two exclusive blocks and a singleton block for
each common label. In this partition the two kinds of exclusion edges
removed in deletion transport are exactly the cross-block edges.
-/

namespace BoseEinstein

variable {A : Type*} [DecidableEq A]

/-- The exclusive blocks are indexed by `false` (first support) and
`true` (second support). A common label indexes its own block. -/
abbrev DeletionLabelBlock (S₁ S₂ : Finset A) :=
  Bool ⊕ ↥(S₁ ∩ S₂)

/-- Assign a label in the selected union to its block. -/
def deletionLabelBlockOf (S₁ S₂ : Finset A) (a : ↥(S₁ ∪ S₂)) :
    DeletionLabelBlock S₁ S₂ :=
  if h₁ : (a : A) ∈ S₁ then
    if h₂ : (a : A) ∈ S₂ then Sum.inr ⟨a, Finset.mem_inter.mpr ⟨h₁, h₂⟩⟩
    else Sum.inl false
  else Sum.inl true

/-- The labels of a block, as a fiber of the block assignment. -/
abbrev DeletionBlockLabels (S₁ S₂ : Finset A) (b : DeletionLabelBlock S₁ S₂) :=
  {a : ↥(S₁ ∪ S₂) // deletionLabelBlockOf S₁ S₂ a = b}

/-- Forgetting the block index identifies the disjoint union of the blocks
with the union of the two selected supports. -/
def deletionLabelBlockEquiv (S₁ S₂ : Finset A) :
    (Σ b, DeletionBlockLabels S₁ S₂ b) ≃ ↥(S₁ ∪ S₂) :=
  Equiv.sigmaFiberEquiv (deletionLabelBlockOf S₁ S₂)

@[simp] theorem deletionLabelBlockOf_equiv_apply (S₁ S₂ : Finset A)
    (a : Σ b, DeletionBlockLabels S₁ S₂ b) :
    deletionLabelBlockOf S₁ S₂ (deletionLabelBlockEquiv S₁ S₂ a) = a.1 :=
  a.2.2

@[simp] theorem deletionLabelBlockOf_eq_left_iff (S₁ S₂ : Finset A)
    (a : ↥(S₁ ∪ S₂)) :
    deletionLabelBlockOf S₁ S₂ a = Sum.inl false ↔ (a : A) ∈ S₁ \ S₂ := by
  by_cases h₁ : (a : A) ∈ S₁ <;> by_cases h₂ : (a : A) ∈ S₂ <;>
    simp [deletionLabelBlockOf, Finset.mem_sdiff, h₁, h₂]

@[simp] theorem deletionLabelBlockOf_eq_right_iff (S₁ S₂ : Finset A)
    (a : ↥(S₁ ∪ S₂)) :
    deletionLabelBlockOf S₁ S₂ a = Sum.inl true ↔ (a : A) ∈ S₂ \ S₁ := by
  have ha := Finset.mem_union.mp a.2
  by_cases h₁ : (a : A) ∈ S₁ <;> by_cases h₂ : (a : A) ∈ S₂ <;>
    simp_all [deletionLabelBlockOf, Finset.mem_sdiff]

@[simp] theorem deletionLabelBlockOf_eq_shared_iff (S₁ S₂ : Finset A)
    (a : ↥(S₁ ∪ S₂)) (b : ↥(S₁ ∩ S₂)) :
    deletionLabelBlockOf S₁ S₂ a = Sum.inr b ↔ (a : A) = (b : A) := by
  constructor
  · intro h
    by_cases h₁ : (a : A) ∈ S₁ <;> by_cases h₂ : (a : A) ∈ S₂ <;>
      simp_all [deletionLabelBlockOf]
    exact congrArg Subtype.val h
  · intro h
    have h₁ : (a : A) ∈ S₁ := h.symm ▸ (Finset.mem_inter.mp b.2).1
    have h₂ : (a : A) ∈ S₂ := h.symm ▸ (Finset.mem_inter.mp b.2).2
    rw [deletionLabelBlockOf, dite_eq_left h₁, dite_eq_left h₂]
    exact congrArg Sum.inr (Subtype.ext h)

/-- The first exclusive block consists of the first support difference. -/
def deletionExclusiveLeftEquiv (S₁ S₂ : Finset A) :
    DeletionBlockLabels S₁ S₂ (Sum.inl false) ≃ ↥(S₁ \ S₂) where
  toFun a := ⟨a.1, (deletionLabelBlockOf_eq_left_iff S₁ S₂ a.1).mp a.2⟩
  invFun a :=
    ⟨⟨a, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp a.2).1)⟩,
      (deletionLabelBlockOf_eq_left_iff S₁ S₂ _).mpr a.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The second exclusive block consists of the second support difference. -/
def deletionExclusiveRightEquiv (S₁ S₂ : Finset A) :
    DeletionBlockLabels S₁ S₂ (Sum.inl true) ≃ ↥(S₂ \ S₁) where
  toFun a := ⟨a.1, (deletionLabelBlockOf_eq_right_iff S₁ S₂ a.1).mp a.2⟩
  invFun a :=
    ⟨⟨a, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp a.2).1)⟩,
      (deletionLabelBlockOf_eq_right_iff S₁ S₂ _).mpr a.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- A block indexed by a common label consists of that label alone. -/
def deletionSharedLabelEquiv (S₁ S₂ : Finset A) (b : ↥(S₁ ∩ S₂)) :
    DeletionBlockLabels S₁ S₂ (Sum.inr b) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ :=
    ⟨⟨b, Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp b.2).1)⟩,
      (deletionLabelBlockOf_eq_shared_iff S₁ S₂ _ b).mpr rfl⟩
  left_inv a := Subtype.ext (Subtype.ext
    ((deletionLabelBlockOf_eq_shared_iff S₁ S₂ a.1 b).mp a.2).symm)
  right_inv _ := Subsingleton.elim _ _

/-- A discarded edge joins the two exclusive blocks or is incident to a
common label and another label in the selected union. Both orientations
are allowed. -/
def DeletionDiscardedPair (S₁ S₂ : Finset A) (a b : A) : Prop :=
  (a ∈ S₁ \ S₂ ∧ b ∈ S₂ \ S₁) ∨ (b ∈ S₁ \ S₂ ∧ a ∈ S₂ \ S₁) ∨
    (a ∈ S₁ ∩ S₂ ∧ a ≠ b ∧ b ∈ S₁ ∪ S₂) ∨
    (b ∈ S₁ ∩ S₂ ∧ b ≠ a ∧ a ∈ S₁ ∪ S₂)

instance (S₁ S₂ : Finset A) (a b : A) : Decidable (DeletionDiscardedPair S₁ S₂ a b) := by
  unfold DeletionDiscardedPair
  infer_instance

theorem DeletionDiscardedPair.cross {S₁ S₂ : Finset A} {a b : A}
    (h : DeletionDiscardedPair S₁ S₂ a b) :
    (a ∈ S₁ ∧ b ∈ S₂) ∨ (b ∈ S₁ ∧ a ∈ S₂) := by
  simp only [DeletionDiscardedPair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at h
  tauto

theorem deletionDiscardedPair_iff_blockOf_ne (S₁ S₂ : Finset A)
    (a b : ↥(S₁ ∪ S₂)) :
    DeletionDiscardedPair S₁ S₂ a b ↔
      deletionLabelBlockOf S₁ S₂ a ≠ deletionLabelBlockOf S₁ S₂ b := by
  have ha := Finset.mem_union.mp a.2
  have hb := Finset.mem_union.mp b.2
  by_cases ha₁ : (a : A) ∈ S₁ <;> by_cases ha₂ : (a : A) ∈ S₂ <;>
    by_cases hb₁ : (b : A) ∈ S₁ <;> by_cases hb₂ : (b : A) ∈ S₂ <;>
    simp_all [DeletionDiscardedPair, deletionLabelBlockOf, Finset.mem_sdiff,
      Finset.mem_inter, ne_comm]
  all_goals
    intro hab
    subst b
    contradiction

theorem deletionDiscardedPair_iff_block_ne (S₁ S₂ : Finset A)
    (a b : Σ i, DeletionBlockLabels S₁ S₂ i) :
    DeletionDiscardedPair S₁ S₂ (deletionLabelBlockEquiv S₁ S₂ a)
      (deletionLabelBlockEquiv S₁ S₂ b) ↔ a.1 ≠ b.1 := by
  rw [deletionDiscardedPair_iff_blockOf_ne, deletionLabelBlockOf_equiv_apply,
    deletionLabelBlockOf_equiv_apply]

/-- Reindex an exclusion graph on the selected union by block labels. -/
def deletionLabelEdges (S₁ S₂ : Finset A) (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) :
    Finset ((Σ i, DeletionBlockLabels S₁ S₂ i) × (Σ i, DeletionBlockLabels S₁ S₂ i)) :=
  E.map ((deletionLabelBlockEquiv S₁ S₂).symm.prodCongr
    (deletionLabelBlockEquiv S₁ S₂).symm).toEmbedding

@[simp] theorem mem_deletionLabelEdges (S₁ S₂ : Finset A)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂)))
    (e : (Σ i, DeletionBlockLabels S₁ S₂ i) × (Σ i, DeletionBlockLabels S₁ S₂ i)) :
    e ∈ deletionLabelEdges S₁ S₂ E ↔
      (deletionLabelBlockEquiv S₁ S₂ e.1, deletionLabelBlockEquiv S₁ S₂ e.2) ∈ E := by
  let equiv := (deletionLabelBlockEquiv S₁ S₂).prodCongr (deletionLabelBlockEquiv S₁ S₂)
  change e ∈ E.map equiv.symm.toEmbedding ↔ equiv e ∈ E
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hp
  · intro he
    exact ⟨equiv e, he, equiv.symm_apply_apply e⟩

/-- Removing the two kinds of edges specified for deletion transport is
exactly the cross-block filter on the reindexed graph. -/
theorem deletionLabelEdges_filter_discarded (S₁ S₂ : Finset A)
    (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂))) :
    deletionLabelEdges S₁ S₂ (E.filter (fun e ↦ DeletionDiscardedPair S₁ S₂ e.1 e.2)) =
      (deletionLabelEdges S₁ S₂ E).filter (fun e ↦ e.1.1 ≠ e.2.1) := by
  ext e
  simp only [mem_deletionLabelEdges, Finset.mem_filter, deletionDiscardedPair_iff_block_ne]

end BoseEinstein

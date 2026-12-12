import BoseEinstein.DeletionTransportEncounterCountBlocks
import BoseEinstein.DeletionTransportGibbsEdgeLoss
import BoseEinstein.DeletionTransportLabelBlocksMeasure

/-!
# The finite Gibbs overlap in route-label coordinates

Each draw selects its exclusive block and every common block. The shared
label budget counts the common blocks with the unchanged initial label
removed. The cross-block graph has the encounter count of the original
selected labels.
-/

namespace BoseEinstein

open MeasureTheory

variable {A : Type*} [DecidableEq A]

/-- Which blocks a draw resamples. The Boolean chooses its exclusive block. -/
def deletionSelectedBlocks (S₁ S₂ : Finset A) (second : Bool) :
    Finset (DeletionLabelBlock S₁ S₂) :=
  insert (Sum.inl second) (Finset.univ.map Function.Embedding.inr)

/-- The common blocks other than the fixed initial label. -/
def deletionCommonNoninitialBlocks (S₁ S₂ : Finset A) (initial : A) :
    Finset (DeletionLabelBlock S₁ S₂) :=
  Finset.univ.map
    (⟨fun a : ↥((S₁ ∩ S₂).erase initial) ↦
        Sum.inr ⟨a, Finset.mem_of_mem_erase a.2⟩,
      fun a b h ↦ by
        have h' : (⟨(a : A), Finset.mem_of_mem_erase a.2⟩ : ↥(S₁ ∩ S₂)) =
            ⟨(b : A), Finset.mem_of_mem_erase b.2⟩ := Sum.inr.inj h
        exact Subtype.ext (congrArg (fun a : ↥(S₁ ∩ S₂) ↦ (a : A)) h')⟩ :
      ↥((S₁ ∩ S₂).erase initial) ↪ DeletionLabelBlock S₁ S₂)

@[simp] theorem deletionCommonNoninitialBlocks_card (S₁ S₂ : Finset A) (initial : A) :
    (deletionCommonNoninitialBlocks S₁ S₂ initial).card = ((S₁ ∩ S₂).erase initial).card := by
  simp [deletionCommonNoninitialBlocks]

@[simp] theorem deletionLabelBlockOf_mem_selectedBlocks_left (S₁ S₂ : Finset A)
    (a : ↥(S₁ ∪ S₂)) :
    deletionLabelBlockOf S₁ S₂ a ∈ deletionSelectedBlocks S₁ S₂ false ↔ (a : A) ∈ S₁ := by
  by_cases ha₁ : (a : A) ∈ S₁ <;> by_cases ha₂ : (a : A) ∈ S₂ <;>
    simp [deletionSelectedBlocks, deletionLabelBlockOf, ha₁, ha₂, Finset.mem_map]

@[simp] theorem deletionLabelBlockOf_mem_selectedBlocks_right (S₁ S₂ : Finset A)
    (a : ↥(S₁ ∪ S₂)) :
    deletionLabelBlockOf S₁ S₂ a ∈ deletionSelectedBlocks S₁ S₂ true ↔ (a : A) ∈ S₂ := by
  have h := Finset.mem_union.mp a.2
  by_cases ha₁ : (a : A) ∈ S₁ <;> by_cases ha₂ : (a : A) ∈ S₂ <;>
    simp_all [deletionSelectedBlocks, deletionLabelBlockOf, Finset.mem_map]

/-- The original support restrictions on a pair of tilts give the unchanged
blocks required by the overlap estimate, including the initial block. -/
theorem deletionLabelBlockTilts_unchanged (S₁ S₂ : Finset A) (initial : A)
    {X : Type*} (f g₁ g₂ : ↥(S₁ ∪ S₂) → X → ℝ)
    (h₁ : ∀ a : ↥(S₁ ∪ S₂), (a : A) ∉ S₁ → g₁ a = f a)
    (h₂ : ∀ a : ↥(S₁ ∪ S₂), (a : A) ∉ S₂ → g₂ a = f a)
    (hInit : ∀ a : ↥(S₁ ∪ S₂), (a : A) = initial → g₁ a = f a) :
    let F (b : DeletionLabelBlock S₁ S₂) (a : DeletionBlockLabels S₁ S₂ b) := f a
    let G₁ (b : DeletionLabelBlock S₁ S₂) (a : DeletionBlockLabels S₁ S₂ b) := g₁ a
    let G₂ (b : DeletionLabelBlock S₁ S₂) (a : DeletionBlockLabels S₁ S₂ b) := g₂ a
    (∀ b ∉ deletionSelectedBlocks S₁ S₂ false, G₁ b = F b) ∧
    (∀ b ∉ deletionSelectedBlocks S₁ S₂ true, G₂ b = F b) ∧
    (∀ b ∈ deletionSelectedBlocks S₁ S₂ false ∩ deletionSelectedBlocks S₁ S₂ true,
      b ∉ deletionCommonNoninitialBlocks S₁ S₂ initial → G₁ b = F b ∨ G₂ b = F b) := by
  intro F G₁ G₂
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    funext a
    exact h₁ a (fun ha ↦ hb (a.2 ▸ (deletionLabelBlockOf_mem_selectedBlocks_left S₁ S₂ a).mpr ha))
  · intro b hb
    funext a
    exact h₂ a (fun ha ↦ hb (a.2 ▸ (deletionLabelBlockOf_mem_selectedBlocks_right S₁ S₂ a).mpr ha))
  · intro b hb hNot
    cases b with
    | inl b =>
      cases b <;> simp [deletionSelectedBlocks, Finset.mem_map] at hb
    | inr b =>
      have hi : (b : A) = initial := by
        by_contra h
        apply hNot
        exact Finset.mem_map.mpr ⟨⟨b, Finset.mem_erase.mpr ⟨h, b.2⟩⟩, Finset.mem_univ _, rfl⟩
      left
      funext a
      exact hInit a (((deletionLabelBlockOf_eq_shared_iff S₁ S₂ a b).mp a.2).trans hi)

/-- Reindexing the original Gibbs weight does not remove any edge. -/
theorem deletionGibbsWeight_labelBlockCoordinates (S₁ S₂ : Finset A)
    {X : Type*} [MeasurableSpace X] (E : Finset (↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂)))
    (f : ↥(S₁ ∪ S₂) → X → ℝ) (H : X → X → ℝ) (u : ↥(S₁ ∪ S₂) → X) :
    deletionGibbsWeight (deletionLabelEdges S₁ S₂ E)
      (fun b a ↦ f (deletionLabelBlockEquiv S₁ S₂ ⟨b, a⟩)) H
      (deletionLabelBlockCoordinates S₁ S₂ X u) =
      (∏ a, f a (u a)) * ∏ e ∈ E, H (u e.1) (u e.2) := by
  simp only [deletionGibbsWeight, deletionLabelBlockCoordinates_apply]
  congr 1
  · exact (deletionLabelBlockEquiv S₁ S₂).prod_comp (fun a ↦ f a (u a))
  · rw [deletionLabelEdges, Finset.prod_map]
    refine Finset.prod_congr rfl (fun p _ ↦ ?_)
    let e := deletionLabelBlockEquiv S₁ S₂
    change H (u (e (e.symm p.1))) (u (e (e.symm p.2))) = H (u p.1) (u p.2)
    simp only [Equiv.apply_symm_apply]

/-- Both counts in the Gibbs overlap estimate are bounded by the number
of ordered encounters of the two simple routes. -/
theorem deletionGibbsOverlap_counts_le_of_simple_routes
    {X ι₁ ι₂ : Type*} [DecidableEq X] [Fintype ι₁] [Fintype ι₂]
    (route₁ : ι₁ ↪ X) (route₂ : ι₂ ↪ X) (mark₁ : ι₁ ↪ A) (mark₂ : ι₂ ↪ A)
    (home : A → X) (hHome₁ : ∀ i, home (mark₁ i) = route₁ i)
    (hHome₂ : ∀ i, home (mark₂ i) = route₂ i)
    {S₁ S₂ : Finset A} (hSelected₁ : S₁ = Finset.univ.map mark₁)
    (hSelected₂ : S₂ = Finset.univ.map mark₂) (initial : A)
    (E : Finset ((Σ j, DeletionBlockLabels S₁ S₂ j) × (Σ j, DeletionBlockLabels S₁ S₂ j)))
    (near : X → Finset X) (hSymm : ∀ {x y}, x ∈ near y → y ∈ near x)
    (hRefl : ∀ x, x ∈ near x)
    (hNear : ∀ e ∈ E,
      home (deletionLabelBlockEquiv S₁ S₂ e.1) ∈
        near (home (deletionLabelBlockEquiv S₁ S₂ e.2))) :
    let I := routeEncounterCount (Finset.univ.map route₁) (Finset.univ.map route₂) near
    (deletionCrossBlockEdges E).card ≤ 2 * I ∧
      (deletionCommonNoninitialBlocks S₁ S₂ initial).card ≤ I := by
  rw [deletionCrossBlockEdges_eq_sdiff, deletionCommonNoninitialBlocks_card]
  exact deletionTransport_counts_le_of_simple_routes route₁ route₂ mark₁ mark₂ home hHome₁ hHome₂
    hSelected₁ hSelected₂ initial E near hSymm hRefl hNear

end BoseEinstein

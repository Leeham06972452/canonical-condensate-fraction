import BoseEinstein.DeletionTransportEncounterCount
import BoseEinstein.DeletionTransportLabelBlocks
import BoseEinstein.DeletionTransportSeparatedGibbs

/-!
# The exclusion count for the two selected supports

The retained edge set in the separated Gibbs law has only within-block
edges. Its complement in the original edge set is bounded by the ordered
encounters of the two routes.
-/

namespace BoseEinstein

variable {A X : Type*} [DecidableEq A] [DecidableEq X]

/-- The edge deletions used to factor the Gibbs law cost at most two per
ordered encounter. The graph is allowed to store both orientations of
an exclusion edge. -/
theorem deletionTransport_discardedEdges_card_le
    {S₁ S₂ : Finset A}
    (E : Finset ((Σ j, DeletionBlockLabels S₁ S₂ j) × (Σ j, DeletionBlockLabels S₁ S₂ j)))
    (home : A → X) (first second : Finset X) (near : X → Finset X)
    (hHome₁ : Set.MapsTo home (↑S₁ : Set A) (↑first : Set X))
    (hHome₂ : Set.MapsTo home (↑S₂ : Set A) (↑second : Set X))
    (hInj₁ : Set.InjOn home (↑S₁ : Set A)) (hInj₂ : Set.InjOn home (↑S₂ : Set A))
    (hSymm : ∀ {x y}, x ∈ near y → y ∈ near x)
    (hNear : ∀ e ∈ E,
      home (deletionLabelBlockEquiv S₁ S₂ e.1) ∈
        near (home (deletionLabelBlockEquiv S₁ S₂ e.2))) :
    (E \ deletionSeparatedEdges E).card ≤ 2 * routeEncounterCount first second near := by
  classical
  let label (a : Σ j, DeletionBlockLabels S₁ S₂ j) : A := deletionLabelBlockEquiv S₁ S₂ a
  let selected₁ : Set (Σ j, DeletionBlockLabels S₁ S₂ j) := {a | label a ∈ S₁}
  let selected₂ : Set (Σ j, DeletionBlockLabels S₁ S₂ j) := {a | label a ∈ S₂}
  have hLabel : Function.Injective label := by
    intro a b h
    exact (deletionLabelBlockEquiv S₁ S₂).injective (Subtype.ext h)
  refine deletionEdge_card_le_two_mul_routeEncounterCount _ selected₁ selected₂
    (home ∘ label) first second near ?_ ?_ ?_ ?_ hSymm ?_ ?_
  · intro a ha
    exact hHome₁ ha
  · intro a ha
    exact hHome₂ ha
  · intro a ha b hb h
    exact hLabel (hInj₁ ha hb h)
  · intro a ha b hb h
    exact hLabel (hInj₂ ha hb h)
  · intro e he
    exact hNear e (Finset.mem_sdiff.mp he).1
  · intro e he
    obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp he
    have hCross : e.1.1 ≠ e.2.1 := by
      intro hEq
      apply hOut
      simpa only [deletionSeparatedEdges, Finset.mem_filter] using And.intro hIn hEq
    exact ((deletionDiscardedPair_iff_block_ne S₁ S₂ e.1 e.2).mpr hCross).cross

/-- For two simple routes that select one mark at each home, the number
of discarded exclusions is at most twice the encounter count and the
number of common noninitial marks is at most the encounter count. -/
theorem deletionTransport_counts_le_of_simple_routes
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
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
    (E \ deletionSeparatedEdges E).card ≤ 2 * I ∧ ((S₁ ∩ S₂).erase initial).card ≤ I := by
  subst S₁
  subst S₂
  obtain ⟨hMap₁, hInj₁⟩ := deletionSelectedHomes route₁ mark₁ home hHome₁
  obtain ⟨hMap₂, hInj₂⟩ := deletionSelectedHomes route₂ mark₂ home hHome₂
  constructor
  · exact deletionTransport_discardedEdges_card_le E home _ _ near
      hMap₁ hMap₂ hInj₁ hInj₂ hSymm hNear
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (deletionCommonLabels_card_le_routeEncounterCount _ _ home _ _ near hMap₁ hMap₂ hInj₁ hRefl)

end BoseEinstein

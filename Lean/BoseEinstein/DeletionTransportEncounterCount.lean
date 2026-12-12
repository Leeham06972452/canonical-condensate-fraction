import BoseEinstein.RouteEncounterMoment
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Basic

/-!
# Charging cross-block exclusions to route encounters

Each selected label has its home on the route that selected it. On each
draw, distinct selected labels have distinct homes since the route is
simple and exactly one label is selected per site. An exclusion across
blocks can be oriented from one draw to the other, with either choice
available for a common label.
-/

namespace BoseEinstein

variable {L X : Type*} [DecidableEq X]

/-- An ordered nearby pair, indexed first by its site on the second route. -/
def deletionRouteEncounterPairs (first second : Finset X) (near : X → Finset X) :
    Finset (Σ _ : X, X) :=
  second.sigma fun y ↦ near y ∩ first

theorem deletionRouteEncounterPairs_card (first second : Finset X) (near : X → Finset X) :
    (deletionRouteEncounterPairs first second near).card =
      routeEncounterCount first second near := by
  rw [deletionRouteEncounterPairs, Finset.card_sigma, routeEncounterCount]

/-- Recording the original orientation of an edge distinguishes both
possible charges to the same ordered pair of nearby sites. -/
theorem deletionEdge_card_le_two_mul_routeEncounterCount
    (E : Finset (L × L)) (selected₁ selected₂ : Set L) (home : L → X)
    (first second : Finset X) (near : X → Finset X)
    (hHome₁ : Set.MapsTo home selected₁ (↑first : Set X))
    (hHome₂ : Set.MapsTo home selected₂ (↑second : Set X))
    (hInj₁ : Set.InjOn home selected₁) (hInj₂ : Set.InjOn home selected₂)
    (hSymm : ∀ {x y}, x ∈ near y → y ∈ near x)
    (hNear : ∀ e ∈ E, home e.1 ∈ near (home e.2))
    (hOrient : ∀ e ∈ E,
      (e.1 ∈ selected₁ ∧ e.2 ∈ selected₂) ∨ (e.2 ∈ selected₁ ∧ e.1 ∈ selected₂)) :
    E.card ≤ 2 * routeEncounterCount first second near := by
  classical
  let forward (e : L × L) : Prop := e.1 ∈ selected₁ ∧ e.2 ∈ selected₂
  let charge (e : L × L) : Bool × (Σ _ : X, X) :=
    if forward e then (false, ⟨home e.2, home e.1⟩) else (true, ⟨home e.1, home e.2⟩)
  let target := (Finset.univ : Finset Bool) ×ˢ deletionRouteEncounterPairs first second near
  have hMap : ∀ e ∈ E, charge e ∈ target := by
    intro e he
    by_cases hf : forward e
    · dsimp only [charge, target]
      rw [ite_eq_left hf]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
        ⟨hHome₂ hf.2, Finset.mem_inter.mpr ⟨hNear e he, hHome₁ hf.1⟩⟩⟩
    · obtain ⟨h₁, h₂⟩ := (hOrient e he).resolve_left hf
      dsimp only [charge, target]
      rw [ite_eq_right hf]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
        ⟨hHome₂ h₂, Finset.mem_inter.mpr ⟨hSymm (hNear e he), hHome₁ h₁⟩⟩⟩
  have hInj : Set.InjOn charge (↑E : Set (L × L)) := by
    intro e he f hf h
    by_cases heF : forward e <;> by_cases hfF : forward f
    · simp only [charge, ite_eq_left heF, ite_eq_left hfF] at h
      exact Prod.ext
        (hInj₁ heF.1 hfF.1 (congrArg (fun p : Bool × (Σ _ : X, X) ↦ p.2.2) h))
        (hInj₂ heF.2 hfF.2 (congrArg (fun p : Bool × (Σ _ : X, X) ↦ p.2.1) h))
    · simp only [charge, ite_eq_left heF, ite_eq_right hfF] at h
      cases congrArg Prod.fst h
    · simp only [charge, ite_eq_right heF, ite_eq_left hfF] at h
      cases congrArg Prod.fst h
    · obtain ⟨he₁, he₂⟩ := (hOrient e he).resolve_left heF
      obtain ⟨hf₁, hf₂⟩ := (hOrient f hf).resolve_left hfF
      simp only [charge, ite_eq_right heF, ite_eq_right hfF] at h
      exact Prod.ext
        (hInj₂ he₂ hf₂ (congrArg (fun p : Bool × (Σ _ : X, X) ↦ p.2.1) h))
        (hInj₁ he₁ hf₁ (congrArg (fun p : Bool × (Σ _ : X, X) ↦ p.2.2) h))
  calc
    E.card ≤ target.card := Finset.card_le_card_of_injOn charge hMap hInj
    _ = 2 * routeEncounterCount first second near := by
      simp [target, Finset.card_product, deletionRouteEncounterPairs_card]

omit [DecidableEq X] in
/-- The positions at which a simple route selects its labels give a home
map into its site support, injective on the labels it selects. -/
theorem deletionSelectedHomes {ι : Type*} [Fintype ι]
    (route : ι ↪ X) (mark : ι ↪ L) (home : L → X)
    (hHome : ∀ i, home (mark i) = route i) :
    Set.MapsTo home (↑(Finset.univ.map mark) : Set L) (↑(Finset.univ.map route) : Set X) ∧
      Set.InjOn home (↑(Finset.univ.map mark) : Set L) := by
  constructor
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    rw [hHome i]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    rw [hHome i, hHome j] at hab
    exact congrArg mark (route.injective hab)

/-- Each common label contributes a distinct encounter at its shared home. -/
theorem deletionCommonLabels_card_le_routeEncounterCount [DecidableEq L]
    (selected₁ selected₂ : Finset L) (home : L → X)
    (first second : Finset X) (near : X → Finset X)
    (hHome₁ : Set.MapsTo home (↑selected₁ : Set L) (↑first : Set X))
    (hHome₂ : Set.MapsTo home (↑selected₂ : Set L) (↑second : Set X))
    (hInj₁ : Set.InjOn home (↑selected₁ : Set L)) (hRefl : ∀ x, x ∈ near x) :
    (selected₁ ∩ selected₂).card ≤ routeEncounterCount first second near := by
  rw [← deletionRouteEncounterPairs_card]
  apply Finset.card_le_card_of_injOn (fun a ↦ (⟨home a, home a⟩ : Σ _ : X, X))
  · intro a ha
    have ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_sigma.mpr
      ⟨hHome₂ ha₂, Finset.mem_inter.mpr ⟨hRefl _, hHome₁ ha₁⟩⟩
  · intro a ha b hb h
    exact hInj₁ (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 (congrArg Sigma.fst h)

end BoseEinstein

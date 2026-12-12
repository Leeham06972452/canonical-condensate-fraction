import BoseEinstein.RouteRefinementLaw

/-!
# Independent route samples

The independent product of two route laws is the coordinate product law on
the disjoint union of their draw indices.
-/

namespace BoseEinstein.GoodSiteRouting

universe u

variable {A B : Type*} {α : A → Type u} {β : B → Type u}

instance sumRouteDrawFintype [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (i : A ⊕ B) :
    Fintype (Sum.elim α β i) :=
  match i with
  | .inl a => inferInstanceAs (Fintype (α a))
  | .inr b => inferInstanceAs (Fintype (β b))

instance sumRouteDrawNonempty [∀ i, Nonempty (α i)] [∀ i, Nonempty (β i)] (i : A ⊕ B) :
    Nonempty (Sum.elim α β i) :=
  match i with
  | .inl a => inferInstanceAs (Nonempty (α a))
  | .inr b => inferInstanceAs (Nonempty (β b))

/-- Restriction to the coordinates of the two routes. -/
def sumRouteDrawEquiv : ((i : A ⊕ B) → Sum.elim α β i) ≃ ((i : A) → α i) × ((i : B) → β i) where
  toFun ω := (fun i ↦ ω (.inl i), fun i ↦ ω (.inr i))
  invFun ω i := match i with
    | .inl a => ω.1 a
    | .inr b => ω.2 b
  left_inv ω := by funext i; cases i <;> rfl
  right_inv _ := rfl

variable [Fintype A] [Fintype B] [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]

theorem routeDrawMass_sum (ω : (i : A ⊕ B) → Sum.elim α β i) :
    routeDrawMass ω = routeDrawMass (fun i ↦ ω (.inl i)) * routeDrawMass (fun i ↦ ω (.inr i)) := by
  simp only [routeDrawMass, Fintype.prod_sum_type]

variable [DecidableEq A] [DecidableEq B]

theorem routeDrawMass_sum_expect (f : ((i : A) → α i) → ((i : B) → β i) → ℝ) :
    ∑ ω : (i : A ⊕ B) → Sum.elim α β i,
      routeDrawMass ω * f (fun i ↦ ω (.inl i)) (fun i ↦ ω (.inr i)) =
    ∑ x : (i : A) → α i, ∑ y : (i : B) → β i, routeDrawMass x * routeDrawMass y * f x y := by
  let g (p : ((i : A) → α i) × ((i : B) → β i)) := routeDrawMass p.1 * routeDrawMass p.2 * f p.1 p.2
  simp_rw [routeDrawMass_sum]
  exact ((sumRouteDrawEquiv (α := α) (β := β)).sum_comp g).trans (Fintype.sum_prod_type g)

end BoseEinstein.GoodSiteRouting

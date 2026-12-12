import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Symmetry factors for collections of rings and strings

Group the components by kind and length. Within any one class, the
divisor comes from ordering its components and choosing one root per
component. For a ring the root count is its length, and for a string
there is a unique first label.
-/

namespace BoseEinstein.MarkedSegment

variable {J : Type*} [Fintype J]

/-- The number of ways to order the components within each class
and root each of them. A class with `r` rings of length `j`
contributes `r! * j^r`. For a string class, its one possible root
gives only the factorial. -/
theorem card_component_orderings_and_roots
    (Components : J → Type*) [∀ j, Fintype (Components j)]
    (Roots : ∀ j, Components j → Type*) [∀ j c, Fintype (Roots j c)]
    (rootCount : J → ℕ) (hroot : ∀ j c, Fintype.card (Roots j c) = rootCount j) :
    Nat.card (∀ j, (Fin (Fintype.card (Components j)) ≃ Components j) ×
      (∀ c : Components j, Roots j c)) =
      ∏ j, (Fintype.card (Components j)).factorial *
        rootCount j ^ Fintype.card (Components j) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivFin (Components j)).symm,
    Fintype.card_fin, Fintype.card_pi]
  simp [hroot]

end BoseEinstein.MarkedSegment

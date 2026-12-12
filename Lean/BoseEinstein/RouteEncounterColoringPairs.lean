import BoseEinstein.RouteEncounterColoring
import Mathlib.Data.Finset.Sum

/-!
# A uniform coloring for encounter pairs on two parent paths

Each parent uses its own waypoint and the portals on its incident path
edges. A waypoint participates in at most 27 encounters and a portal can
participate at both of its endpoints.
-/

namespace BoseEinstein

open Finset

/-- The draw indices available to a parent on a path with `m` edges. -/
def routeParentDraws (m : ℕ) (i : Fin (m + 1)) : Finset (Fin m ⊕ Fin (m + 1)) :=
  (univ.filter fun e ↦ e.castSucc = i ∨ e.succ = i).disjSum {i}

@[simp] theorem mem_routeParentDraws_portal {m : ℕ} {i : Fin (m + 1)} {e : Fin m} :
    Sum.inl e ∈ routeParentDraws m i ↔ e.castSucc = i ∨ e.succ = i := by
  simp [routeParentDraws]

@[simp] theorem mem_routeParentDraws_waypoint {m : ℕ} {i j : Fin (m + 1)} :
    Sum.inr j ∈ routeParentDraws m i ↔ j = i := by
  simp [routeParentDraws]

theorem card_routeParentDraws_le {m : ℕ} (i : Fin (m + 1)) :
    (routeParentDraws m i).card ≤ 3 := by
  have hStart : (univ.filter fun e : Fin m ↦ e.castSucc = i).card ≤ 1 := by
    refine card_le_one.mpr fun e he f hf ↦ Fin.ext ?_
    exact congrArg (fun x : Fin (m + 1) ↦ x.val) ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  have hEnd : (univ.filter fun e : Fin m ↦ e.succ = i).card ≤ 1 := by
    refine card_le_one.mpr fun e he f hf ↦ Fin.ext ?_
    have h := congrArg Fin.val ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
    exact Nat.add_right_cancel h
  have hUnion : (univ.filter fun e : Fin m ↦ e.castSucc = i ∨ e.succ = i) =
      (univ.filter fun e ↦ e.castSucc = i) ∪ (univ.filter fun e ↦ e.succ = i) := by
    ext e
    simp
  rw [routeParentDraws, card_disjSum, card_singleton, hUnion]
  have h := card_union_le (univ.filter fun e : Fin m ↦ e.castSucc = i)
    (univ.filter fun e : Fin m ↦ e.succ = i)
  omega

/-- The two copies of the path draw indices are distinct, including when
the two paths contain the same parent. -/
def routeEncounterDraws (m n : ℕ) (i : Fin (m + 1) × Fin (n + 1)) :
    Finset ((Fin m ⊕ Fin (m + 1)) ⊕ (Fin n ⊕ Fin (n + 1))) :=
  (routeParentDraws m i.1).disjSum (routeParentDraws n i.2)

theorem card_routeEncounterDraws_le {m n : ℕ} (i : Fin (m + 1) × Fin (n + 1)) :
    (routeEncounterDraws m n i).card ≤ 6 := by
  rw [routeEncounterDraws, card_disjSum]
  exact Nat.add_le_add (card_routeParentDraws_le i.1) (card_routeParentDraws_le i.2)

private theorem card_routeDraw_filter_le {m : ℕ} {ι : Type*} (R : Finset ι)
    (parent : ι → Fin (m + 1)) {b : ℕ}
    (h : ∀ i, (R.filter fun p ↦ parent p = i).card ≤ b) (d : Fin m ⊕ Fin (m + 1)) :
    (R.filter fun p ↦ d ∈ routeParentDraws m (parent p)).card ≤ 2 * b := by
  classical
  cases d with
  | inl e =>
    have hUnion : (R.filter fun p ↦ Sum.inl e ∈ routeParentDraws m (parent p)) =
        (R.filter fun p ↦ parent p = e.castSucc) ∪ (R.filter fun p ↦ parent p = e.succ) := by
      ext p
      simp [eq_comm, and_or_left]
    rw [hUnion]
    exact (card_union_le _ _).trans ((Nat.add_le_add (h _) (h _)).trans_eq (two_mul _).symm)
  | inr i =>
    have hFilter : (R.filter fun p ↦ Sum.inr i ∈ routeParentDraws m (parent p)) =
        (R.filter fun p ↦ parent p = i) := by
      ext p
      simp [eq_comm]
    rw [hFilter]
    exact (h i).trans (by omega)

/-- If each parent has at most 27 partners, 319 colors suffice for the
encounter counts. Each count uses at most six draws, and each of its draws
occurs in at most 53 other counts. -/
theorem routeEncounter_pair_coloring {m n : ℕ} (R : Finset (Fin (m + 1) × Fin (n + 1)))
    (hFirst : ∀ i, (R.filter fun p ↦ p.1 = i).card ≤ 27)
    (hSecond : ∀ i, (R.filter fun p ↦ p.2 = i).card ≤ 27) :
    ∃ c : (Fin (m + 1) × Fin (n + 1)) → Fin 319,
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → c i = c j →
        Disjoint (routeEncounterDraws m n i) (routeEncounterDraws m n j) := by
  refine routeEncounter_exists_coloring (k := 6) (m := 54) R (routeEncounterDraws m n)
    (fun i _ ↦ card_routeEncounterDraws_le i) ?_
  intro d
  cases d with
  | inl d => simpa [routeEncounterDraws] using card_routeDraw_filter_le R Prod.fst hFirst d
  | inr d => simpa [routeEncounterDraws] using card_routeDraw_filter_le R Prod.snd hSecond d

end BoseEinstein

import BoseEinstein.GoodSiteRoutingNeighborhood
import BoseEinstein.RouteEncounterColoringPairs

/-!
# Applying the encounter coloring on the periodic grid
-/

namespace BoseEinstein.GoodSiteRouting

open Finset

private theorem card_le_of_periodicNear {ι : Type*} {q : ℕ} (T : Finset ι)
    (f : ι → Child q) (p : Child q) (hInj : Set.InjOn f (T : Set ι))
    (hNear : ∀ i ∈ T, PeriodicNear 1 p (f i)) : T.card ≤ 27 := by
  calc
    T.card = (T : Set ι).ncard := by simp
    _ ≤ {x : Child q | PeriodicNear 1 p x}.ncard :=
      Set.ncard_le_ncard_of_injOn f hNear hInj
    _ ≤ 27 := periodicNear_card 1 p

/-- The row and column cardinality bounds follow from simplicity of the
parent paths and the periodic radius-one neighborhood bound. -/
theorem routeEncounter_pair_partner_bounds {q m n : ℕ}
    (first : Fin (m + 1) → Child q) (second : Fin (n + 1) → Child q)
    (hFirst : Function.Injective first) (hSecond : Function.Injective second)
    (R : Finset (Fin (m + 1) × Fin (n + 1)))
    (hNear : ∀ ij ∈ R, PeriodicNear 1 (first ij.1) (second ij.2)) :
    (∀ i, (R.filter fun ij ↦ ij.1 = i).card ≤ 27) ∧
      (∀ j, (R.filter fun ij ↦ ij.2 = j).card ≤ 27) := by
  constructor
  · intro i
    apply card_le_of_periodicNear _ (fun ij ↦ second ij.2) (first i)
    · intro a ha b hb h
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) (hSecond h)
    · intro ij hij
      obtain ⟨hR, hi⟩ := mem_filter.mp hij
      simpa only [hi] using hNear ij hR
  · intro j
    apply card_le_of_periodicNear _ (fun ij ↦ first ij.1) (second j)
    · intro a ha b hb h
      exact Prod.ext (hFirst h) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · intro ij hij
      obtain ⟨hR, hj⟩ := mem_filter.mp hij
      simpa only [hj] using (hNear ij hR).symm

/-- The encounters of two simple periodic paths split into at most 319
classes with pairwise disjoint draw supports. -/
theorem routeEncounter_pair_coloring_periodic {q m n : ℕ}
    (first : Fin (m + 1) → Child q) (second : Fin (n + 1) → Child q)
    (hFirst : Function.Injective first) (hSecond : Function.Injective second)
    (R : Finset (Fin (m + 1) × Fin (n + 1)))
    (hNear : ∀ ij ∈ R, PeriodicNear 1 (first ij.1) (second ij.2)) :
    ∃ c : (Fin (m + 1) × Fin (n + 1)) → Fin 319,
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → c i = c j →
        Disjoint (routeEncounterDraws m n i) (routeEncounterDraws m n j) := by
  obtain ⟨hRow, hCol⟩ := routeEncounter_pair_partner_bounds first second hFirst hSecond R hNear
  exact routeEncounter_pair_coloring R hRow hCol

end BoseEinstein.GoodSiteRouting

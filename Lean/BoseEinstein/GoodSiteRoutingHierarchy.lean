import BoseEinstein.GoodSiteRoutingTorus

/-!
# Multilevel deterministic refinement

Starting with a single top block, the safe ancestors of the two prescribed
endpoints are enough to construct a simple good path at every depth.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

private def resize {n m : ℕ} (h : n = m) : Child n ≃ Child m := Equiv.cast (congrArg Child h)

private theorem resize_adj {n m : ℕ} (h : n = m) {x y : Child n} :
    (periodicGrid m).Adj (resize h x) (resize h y) ↔ (periodicGrid n).Adj x y := by
  subst m
  rfl

def nextPoint (b j : ℕ) (x : Child (b ^ j) × Child b) : Child (b ^ (j + 1)) :=
  resize (Nat.pow_succ b j).symm (finePoint x)

private def nextMap (b j : ℕ) : fineGrid (b ^ j) b →g periodicGrid (b ^ (j + 1)) :=
  ⟨nextPoint b j, fun h ↦ (resize_adj _).2 h⟩

private theorem nextMap_injective (b j : ℕ) : Function.Injective (nextMap b j) :=
  (resize (Nat.pow_succ b j).symm).injective.comp finePoint_injective

/-- The endpoint at depth `j` is obtained by following its first `j` children. -/
def ancestor {b : ℕ} (child : ℕ → Child b) : (j : ℕ) → Child (b ^ j)
  | 0 => fun _ ↦ ⟨0, by simp⟩
  | j + 1 => nextPoint b j (ancestor child j, child j)

/-- Good parents have near bad children. The removed boxes may be chosen so
that all safe children of good parents are good, and parents whose children
are all good remove nothing. -/
theorem exists_hierarchy_obstacles {b : ℕ} (Good : (j : ℕ) → Child (b ^ j) → Prop)
    (hNear : ∀ (j : ℕ) (p : Child (b ^ j)), Good j p → ∀ u v : Child b,
      ¬ Good (j + 1) (nextPoint b j (p, u)) → ¬ Good (j + 1) (nextPoint b j (p, v)) → ¬ Separated u v) :
    ∃ O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b),
      (∀ (j : ℕ) (p : Child (b ^ j)), Good j p → ∀ u : Child b,
        Safe (O j p) u → Good (j + 1) (nextPoint b j (p, u))) ∧
      ∀ (j : ℕ) (p : Child (b ^ j)), (∀ u : Child b, Good (j + 1) (nextPoint b j (p, u))) → O j p = none := by
  classical
  have localObstacle (j : ℕ) (p : Child (b ^ j)) : ∃ O : Option (Obstacle b),
      (Good j p → ∀ u : Child b, Safe O u → Good (j + 1) (nextPoint b j (p, u))) ∧
        ((∀ u : Child b, Good (j + 1) (nextPoint b j (p, u))) → O = none) := by
    by_cases hall : ∀ u : Child b, Good (j + 1) (nextPoint b j (p, u))
    · exact ⟨none, fun _ u _ ↦ hall u, fun _ ↦ rfl⟩
    by_cases hp : Good j p
    · let B := Finset.univ.filter (fun u : Child b ↦ ¬ Good (j + 1) (nextPoint b j (p, u)))
      have hB : ∀ u ∈ B, ∀ v ∈ B, ¬ Separated u v := fun u hu v hv ↦
        hNear j p hp u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      obtain ⟨O, hO⟩ := exists_removed_box B hB
      refine ⟨O, fun _ u hu ↦ ?_, fun h ↦ (hall h).elim⟩
      by_contra h
      exact hO u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hu
    · exact ⟨none, fun h ↦ (hp h).elim, fun _ ↦ rfl⟩
  choose O hGood hEmpty using localObstacle
  exact ⟨O, hGood, hEmpty⟩

/-- The deterministic part of acceptance: a good top block and safe terminal
children at every refinement yield a good simple fine path. -/
theorem exists_hierarchy_path {b depth : ℕ} (hb : 4 ≤ b)
    (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b))
    (Good : (j : ℕ) → Child (b ^ j) → Prop) (x y : ℕ → Child b)
    (hGoodTop : Good 0 (ancestor x 0))
    (hGoodChild : ∀ j < depth, ∀ (p : Child (b ^ j)) (u : Child b),
      Good j p → Safe (O j p) u → Good (j + 1) (nextPoint b j (p, u)))
    (hx : ∀ j < depth, Safe (O j (ancestor x j)) (x j))
    (hy : ∀ j < depth, Safe (O j (ancestor y j)) (y j)) :
    ∃ p : (periodicGrid (b ^ depth)).Path (ancestor x depth) (ancestor y depth),
      ∀ u ∈ (p : (periodicGrid (b ^ depth)).Walk (ancestor x depth) (ancestor y depth)).support,
        Good depth u := by
  classical
  have hW (j : ℕ) (p : Child (b ^ j)) : ∃ w, Safe (O j p) w := by
    let D := {w : Child b | Safe (O j p) w}
    have hD : b ^ 3 - 8 ≤ D.ncard := safe_children_card (O j p)
    have h : D.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hD
      have : 64 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
      omega
    exact h
  have hPath (j : ℕ) (hj : j ≤ depth) :
      ∃ p : (periodicGrid (b ^ j)).Path (ancestor x j) (ancestor y j),
        ∀ u ∈ (p : (periodicGrid (b ^ j)).Walk (ancestor x j) (ancestor y j)).support, Good j u := by
    induction j with
    | zero =>
      refine ⟨⟨.nil, SimpleGraph.Walk.IsPath.mk' (List.nodup_singleton _)⟩, ?_⟩
      intro u hu
      change u ∈ [ancestor x 0] at hu
      rcases List.mem_singleton.mp hu with rfl
      exact hGoodTop
    | succ j ih =>
      have hlt : j < depth := by omega
      obtain ⟨r, hr⟩ := ih (Nat.le_of_lt hlt)
      choose w hw using fun p ↦ hW j p
      obtain ⟨s, hs, _⟩ := exists_periodic_refinement hb (O j) r.val r.property
        (hx j hlt) (hy j hlt) w hw
      let f := nextMap b j
      refine ⟨⟨s.val.map f, s.property.map (nextMap_injective b j)⟩, ?_⟩
      intro u hu
      change u ∈ (s.val.map f).support at hu
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      exact hGoodChild j hlt c.1 c.2 (hr _ (hs c hc).1) (hs c hc).2
  exact hPath depth le_rfl

end BoseEinstein.GoodSiteRouting

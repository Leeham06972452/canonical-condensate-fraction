import BoseEinstein.GoodSiteRouteAcceptance
import BoseEinstein.RouteRefinementGlobalEncounters

/-! # Sampled transitions in an accepted environment -/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph Finset
open private nextMap nextMap_injective from BoseEinstein.GoodSiteRoutingHierarchy

noncomputable section

variable {b depth : ℕ}

/-- A simple path in the fixed environment, containing only good blocks. -/
abbrev GoodRoutePath (Good : (j : ℕ) → Child (b ^ j) → Prop) (x y : ℕ → Child b) (j : ℕ) :=
  {p : (periodicGrid (b ^ j)).Path (ancestor x j) (ancestor y j) //
    ∀ u ∈ p.val.support, Good j u}

noncomputable instance (Good : (j : ℕ) → Child (b ^ j) → Prop) (x y : ℕ → Child b) (j : ℕ) :
    Fintype (GoodRoutePath Good x y j) := by
  classical
  exact Fintype.ofInjective (fun p : GoodRoutePath Good x y j ↦
    (⟨p.val.val.support, p.val.property.support_nodup⟩ : {l : List (Child (b ^ j)) // l.Nodup}))
    (fun p q h ↦ Subtype.ext (Subtype.ext (SimpleGraph.Walk.support_injective (congrArg Subtype.val h))))

noncomputable instance (Good : (j : ℕ) → Child (b ^ j) → Prop) (x y : ℕ → Child b) (j : ℕ) :
    DecidableEq (GoodRoutePath Good x y j) := Classical.decEq _

variable {Good : (j : ℕ) → Child (b ^ j) → Prop}
variable {O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)} {x y : ℕ → Child b}

/-- The sampled hierarchy starts at the unique top block. -/
def acceptedTopRoute (hAccept : Accepted depth Good O x y) : GoodRoutePath Good x y 0 := by
  refine ⟨⟨.nil, Walk.IsPath.mk' (List.nodup_singleton _)⟩, ?_⟩
  intro u hu
  change u ∈ [ancestor x 0] at hu
  rcases List.mem_singleton.mp hu with rfl
  exact hAccept.1

namespace GoodRoutePath

variable {j : ℕ} (p : GoodRoutePath Good x y j)

/-- Use the ordered support of the parent path to choose matching face
coordinates on each crossed edge. -/
def refinementData (hb : 4 ≤ b) (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)) :
    RefinementData (b ^ j) b p.val.val.length :=
  periodicRefinementData hb (fun i ↦ p.val.val.getVert i)
    (fun i i' h ↦ Fin.ext (p.val.property.getVert_injOn (Nat.lt_succ_iff.mp i.isLt)
      (Nat.lt_succ_iff.mp i'.isLt) h)) (O j)
    (fun e ↦ p.val.val.adj_getVert_succ e.isLt)

theorem refinementData_parent_mem (hb : 4 ≤ b)
    (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)) (i : Fin (p.val.val.length + 1)) :
    (p.refinementData hb O).parent i ∈ p.val.val.support := p.val.val.getVert_mem_support i

theorem refinementData_parent_zero (hb : 4 ≤ b)
    (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)) :
    (p.refinementData hb O).parent 0 = ancestor x j := p.val.val.getVert_zero

theorem refinementData_parent_last (hb : 4 ≤ b)
    (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)) :
    (p.refinementData hb O).parent (Fin.last p.val.val.length) = ancestor y j := p.val.val.getVert_length

theorem refinementData_parents_eq_support (hb : 4 ≤ b)
    (O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)) :
    univ.image (p.refinementData hb O).parent = p.val.val.support.toFinset := by
  classical
  ext u
  rw [List.mem_toFinset]
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact p.refinementData_parent_mem hb O i
  · intro hu
    obtain ⟨i, hi, hi'⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    exact mem_image.mpr ⟨⟨i, Nat.lt_succ_of_le hi'⟩, mem_univ _, hi⟩

/-- The prescribed first child belongs to the sampled refinement's safe set. -/
def firstChild (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y) (hj : j < depth) :
    (p.refinementData hb O).waypointSet 0 :=
  ⟨x j, by
    change Safe (O j ((p.refinementData hb O).parent 0)) (x j)
    rw [p.refinementData_parent_zero]
    exact hAccept.2.1 j hj⟩

/-- The prescribed last child belongs to the sampled refinement's safe set. -/
def lastChild (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y) (hj : j < depth) :
    (p.refinementData hb O).waypointSet (Fin.last p.val.val.length) :=
  ⟨y j, by
    change Safe (O j ((p.refinementData hb O).parent (Fin.last p.val.val.length))) (y j)
    rw [p.refinementData_parent_last]
    exact hAccept.2.2 j hj⟩

private theorem sampledPath_parents (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y) (hj : j < depth)
    (ω : (p.refinementData hb O).Sample) (v : Child (b ^ j) × Child b)
    (hv : v ∈ ((p.refinementData hb O).sampledPath hb (p.firstChild hb hAccept hj)
      (p.lastChild hb hAccept hj) ω).val.support) : Good j v.1 := by
  obtain ⟨i, hi⟩ := ((p.refinementData hb O).exists_sampled_path hb (p.firstChild hb hAccept hj)
    (p.lastChild hb hAccept hj) ω).choose_spec.2 v hv
  exact p.property _ (hi.symm ▸ p.refinementData_parent_mem hb O i)

/-- A draw of safe portals and waypoints produces the next good path. -/
def sampledChildRoute (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y) (hj : j < depth)
    (hChild : ∀ (v : Child (b ^ j)) (u : Child b), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint b j (v, u))) (ω : (p.refinementData hb O).Sample) :
    GoodRoutePath Good x y (j + 1) := by
  let R := p.refinementData hb O
  let a := p.firstChild hb hAccept hj
  let z := p.lastChild hb hAccept hj
  let t := R.sampledPath hb a z ω
  have hx : (nextMap b j) (R.parent 0, a.val) = ancestor x (j + 1) := by
    change nextPoint b j (R.parent 0, x j) = nextPoint b j (ancestor x j, x j)
    rw [p.refinementData_parent_zero]
  have hy : (nextMap b j) (R.parent (Fin.last p.val.val.length), z.val) = ancestor y (j + 1) := by
    change nextPoint b j (R.parent (Fin.last p.val.val.length), y j) = nextPoint b j (ancestor y j, y j)
    rw [p.refinementData_parent_last]
  let w := t.val.map (nextMap b j)
  have hw : (w.copy hx hy).IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]
    exact (t.property.map (nextMap_injective b j)).support_nodup
  refine ⟨⟨w.copy hx hy, hw⟩, ?_⟩
  intro u hu
  change u ∈ (w.copy hx hy).support at hu
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact hChild v.1 v.2 (p.sampledPath_parents hb hAccept hj ω v hv) (R.sampledPath_safe hb a z ω v hv)

theorem sampledChildRoute_support (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y) (hj : j < depth)
    (hChild : ∀ (v : Child (b ^ j)) (u : Child b), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint b j (v, u))) (ω : (p.refinementData hb O).Sample) :
    (p.sampledChildRoute hb hAccept hj hChild ω).val.val.support =
      (((p.refinementData hb O).sampledPath hb (p.firstChild hb hAccept hj)
        (p.lastChild hb hAccept hj) ω).val.support.map (nextPoint b j)) := by
  simp only [sampledChildRoute, Walk.support_copy, Walk.support_map]
  rfl

end GoodRoutePath

end
end BoseEinstein.GoodSiteRouting

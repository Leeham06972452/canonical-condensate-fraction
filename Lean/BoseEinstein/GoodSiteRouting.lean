import Mathlib

/-!
# Routing in one block

The children of a block form a three-dimensional grid. A rectangular obstacle
of width at most two in each coordinate has a connected outer one-cell layer,
including when one or more faces meet the boundary of the parent block.
-/

namespace BoseEinstein.GoodSiteRouting

open SimpleGraph

abbrev Axis := Fin 3
abbrev Child (b : ℕ) := Axis → Fin b

variable {b : ℕ}

/-- Face adjacency in the child grid, with no wrap inside a parent. -/
def grid (b : ℕ) : SimpleGraph (Child b) where
  Adj x y := ∃ i, ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val) ∧
    ∀ j, j ≠ i → x j = y j
  symm := by
    constructor
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, hi.symm, fun j hj ↦ (h j hj).symm⟩
  loopless := by
    refine ⟨?_⟩
    rintro x ⟨i, hi, _⟩
    omega

private theorem adjacent_update (x : Child b) (i : Axis) (z : Fin b)
    (h : (x i).val + 1 = z.val ∨ z.val + 1 = (x i).val) :
    (grid b).Adj x (Function.update x i z) := by
  refine ⟨i, ?_, ?_⟩
  · simpa using h
  · intro j hj
    rw [Function.update_of_ne hj]

private theorem walk_append_mem {x y z : Child b} (D : Set (Child b))
    (p : (grid b).Walk x y) (q : (grid b).Walk y z)
    (hp : ∀ c ∈ p.support, c ∈ D) (hq : ∀ c ∈ q.support, c ∈ D) :
    ∀ c ∈ (p.append q).support, c ∈ D := by
  intro c hc
  rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hc with hc | hc
  · exact hp c hc
  · exact hq c hc

/-- A coordinate segment stays in any interval containing its endpoints. -/
theorem exists_axis_walk (lo hi : Axis → ℕ) (x y : Child b) (i : Axis)
    (hx : ∀ j, lo j ≤ (x j).val ∧ (x j).val ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j).val ∧ (y j).val ≤ hi j)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    ∃ p : (grid b).Walk x y,
      p.length ≤ Nat.dist (x i).val (y i).val ∧
      ∀ c ∈ p.support,
        (∀ j, lo j ≤ (c j).val ∧ (c j).val ≤ hi j) ∧ ∀ j, j ≠ i → c j = x j := by
  generalize hd : Nat.dist (x i).val (y i).val = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases he : x i = y i
    · have h : x = y := funext fun j ↦ if hj : j = i then hj ▸ he else hxy j hj
      subst y
      refine ⟨.nil, Nat.zero_le _, ?_⟩
      intro c hc
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
      subst c
      exact ⟨hx, fun _ _ ↦ rfl⟩
    · let z : Fin b := ⟨if (x i).val < (y i).val then (x i).val + 1 else (x i).val - 1, by
          split <;> omega⟩
      let x' := Function.update x i z
      have hx'i : x' i = z := Function.update_self i z x
      have hx'j : ∀ j, j ≠ i → x' j = x j := fun _ hj ↦ Function.update_of_ne hj _ _
      have hne : (x i).val ≠ (y i).val := fun h ↦ he (Fin.ext h)
      have hstep : (x i).val + 1 = z.val ∨ z.val + 1 = (x i).val := by
        dsimp [z]
        split <;> omega
      have hx' : ∀ j, lo j ≤ (x' j).val ∧ (x' j).val ≤ hi j := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [hx'i]
          have h₁ := hx i
          have h₂ := hy i
          dsimp [z]
          split <;> omega
        · rw [hx'j j hj]
          exact hx j
      have hd' : Nat.dist (x' i).val (y i).val + 1 = d := by
        rw [hx'i, ← hd, Nat.dist, Nat.dist]
        dsimp [z]
        split <;> omega
      obtain ⟨p, hp, hs⟩ := ih _ (by omega) x' hx' (fun j hj ↦ (hx'j j hj).trans (hxy j hj)) rfl
      refine ⟨.cons (adjacent_update x i z hstep) p, by simpa [SimpleGraph.Walk.length_cons] using
        (show p.length + 1 ≤ d by omega), ?_⟩
      intro c hc
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hx, fun _ _ ↦ rfl⟩
      · exact ⟨(hs c hc).1, fun j hj ↦ ((hs c hc).2 j hj).trans (hx'j j hj)⟩

/-- The possible fixed transverse coordinates on the three segments. -/
def AxisTrace (order : Equiv.Perm Axis) (x y c : Child b) : Prop :=
  (c (order 1) = x (order 1) ∧ c (order 2) = x (order 2)) ∨
  (c (order 0) = y (order 0) ∧ c (order 2) = x (order 2)) ∨
  (c (order 0) = y (order 0) ∧ c (order 1) = y (order 1))

/-- Axis-aligned routing in a coordinate rectangle with a prescribed order. -/
theorem exists_box_walk_with_trace (lo hi : Axis → ℕ) (x y : Child b)
    (hx : ∀ j, lo j ≤ (x j).val ∧ (x j).val ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j).val ∧ (y j).val ≤ hi j)
    (order : Equiv.Perm Axis) :
    ∃ p : (grid b).Walk x y, p.length ≤ 3 * b ∧
      ∀ c ∈ p.support, (∀ j, lo j ≤ (c j).val ∧ (c j).val ≤ hi j) ∧ AxisTrace order x y c := by
  let x₁ := Function.update x (order 0) (y (order 0))
  let x₂ := Function.update x₁ (order 1) (y (order 1))
  have hupdate (u : Child b) (i : Axis)
      (hu : ∀ j, lo j ≤ (u j).val ∧ (u j).val ≤ hi j) (j : Axis) :
      lo j ≤ (Function.update u i (y i) j).val ∧ (Function.update u i (y i) j).val ≤ hi j := by
    by_cases h : j = i
    · subst j
      simpa using hy i
    · simpa [Function.update_of_ne h] using hu j
  have h₁ : ∀ j, lo j ≤ (x₁ j).val ∧ (x₁ j).val ≤ hi j := hupdate x (order 0) hx
  have h₂ : ∀ j, lo j ≤ (x₂ j).val ∧ (x₂ j).val ≤ hi j := hupdate x₁ (order 1) h₁
  have h01 : order 0 ≠ order 1 := fun h ↦ (by decide : (0 : Axis) ≠ 1) (order.injective h)
  have h02 : order 0 ≠ order 2 := fun h ↦ (by decide : (0 : Axis) ≠ 2) (order.injective h)
  have h12 : order 1 ≠ order 2 := fun h ↦ (by decide : (1 : Axis) ≠ 2) (order.injective h)
  have hlast : ∀ j, j ≠ order 2 → x₂ j = y j := by
    intro j hj
    obtain ⟨k, rfl⟩ := order.surjective j
    fin_cases k
    · simp [x₂, x₁]
    · simp [x₂]
    · exact (hj rfl).elim
  obtain ⟨p, hp, hps⟩ := exists_axis_walk lo hi x x₁ (order 0) hx h₁
    (fun j hj ↦ (Function.update_of_ne hj _ _).symm)
  obtain ⟨q, hq, hqs⟩ := exists_axis_walk lo hi x₁ x₂ (order 1) h₁ h₂
    (fun j hj ↦ (Function.update_of_ne hj _ _).symm)
  obtain ⟨r, hr, hrs⟩ := exists_axis_walk lo hi x₂ y (order 2) h₂ hy hlast
  have hdist (u v : Fin b) : Nat.dist u.val v.val ≤ b := by
    have := u.isLt
    have := v.isLt
    rw [Nat.dist]
    omega
  refine ⟨(p.append q).append r, ?_, ?_⟩
  · have := hdist (x (order 0)) (x₁ (order 0))
    have := hdist (x₁ (order 1)) (x₂ (order 1))
    have := hdist (x₂ (order 2)) (y (order 2))
    simp only [SimpleGraph.Walk.length_append]
    omega
  · apply walk_append_mem _ _ _ (walk_append_mem _ _ _ ?_ ?_) ?_
    · intro c hc
      obtain ⟨hb, hf⟩ := hps c hc
      exact ⟨hb, Or.inl ⟨hf _ h01.symm, hf _ h02.symm⟩⟩
    · intro c hc
      obtain ⟨hb, hf⟩ := hqs c hc
      refine ⟨hb, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · simpa [x₁] using hf _ h01
      · simpa [x₁, Function.update_of_ne h02.symm] using hf _ h12.symm
    · intro c hc
      obtain ⟨hb, hf⟩ := hrs c hc
      exact ⟨hb, Or.inr (Or.inr ⟨(hf _ h02).trans (hlast _ h02),
        (hf _ h12).trans (hlast _ h12)⟩)⟩

theorem exists_box_walk (lo hi : Axis → ℕ) (x y : Child b)
    (hx : ∀ j, lo j ≤ (x j).val ∧ (x j).val ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j).val ∧ (y j).val ≤ hi j)
    (order : Equiv.Perm Axis) :
    ∃ p : (grid b).Walk x y, p.length ≤ 3 * b ∧
      ∀ c ∈ p.support, ∀ j, lo j ≤ (c j).val ∧ (c j).val ≤ hi j := by
  obtain ⟨p, hp, hs⟩ := exists_box_walk_with_trace lo hi x y hx hy order
  exact ⟨p, hp, fun c hc ↦ (hs c hc).1⟩

/-- The smallest rectangle enclosing the bad children will have these bounds. -/
structure Obstacle (b : ℕ) where
  lo : Axis → ℕ
  hi : Axis → ℕ
  lo_le_hi : ∀ i, lo i ≤ hi i
  hi_lt : ∀ i, hi i < b
  width : ∀ i, hi i ≤ lo i + 1

namespace Obstacle

def cells (B : Obstacle b) : Set (Child b) := {c | ∀ i, B.lo i ≤ (c i).val ∧ (c i).val ≤ B.hi i}

def enlarged (B : Obstacle b) : Set (Child b) :=
  {c | ∀ i, B.lo i - 1 ≤ (c i).val ∧ (c i).val ≤ B.hi i + 1}

def layer (B : Obstacle b) : Set (Child b) := B.enlarged \ B.cells

private def slab (B : Obstacle b) (i : Axis) (z : Fin b) : Set (Child b) :=
  {c | c ∈ B.enlarged ∧ c i = z}

private theorem slab_subset_layer (B : Obstacle b) {i : Axis} {z : Fin b}
    (hz : z.val < B.lo i ∨ B.hi i < z.val) : B.slab i z ⊆ B.layer := by
  rintro c ⟨hc, hcz⟩
  refine ⟨hc, fun h ↦ ?_⟩
  have h := h i
  rw [hcz] at h
  omega

private theorem walk_in_slab (B : Obstacle b) {i : Axis} {z : Fin b} {x y : Child b}
    (hx : x ∈ B.slab i z) (hy : y ∈ B.slab i z) :
    ∃ p : (grid b).Walk x y, ∀ c ∈ p.support, c ∈ B.slab i z := by
  let lo (j : Axis) := if j = i then z.val else B.lo j - 1
  let hi (j : Axis) := if j = i then z.val else B.hi j + 1
  have hbounds {u : Child b} (hu : u ∈ B.slab i z) (j : Axis) :
      lo j ≤ (u j).val ∧ (u j).val ≤ hi j := by
    by_cases hj : j = i
    · subst j
      simp [lo, hi, hu.2]
    · simpa [lo, hi, hj] using hu.1 j
  obtain ⟨p, _, hp⟩ := exists_box_walk lo hi x y (hbounds hx) (hbounds hy) (Equiv.refl _)
  refine ⟨p, fun c hc ↦ ?_⟩
  have h := hp c hc
  have hi' := h i
  simp [lo, hi] at hi'
  have he : c i = z := Fin.ext (le_antisymm hi'.2 hi'.1)
  refine ⟨fun j ↦ ?_, he⟩
  by_cases hj : j = i
  · subst j
    rw [he, ← hx.2]
    exact hx.1 i
  · simpa [lo, hi, hj] using h j

private theorem available_slab (B : Obstacle b) (hb : 3 ≤ b) (i : Axis) :
    ∃ z : Fin b, (B.lo i - 1 ≤ z.val ∧ z.val ≤ B.hi i + 1) ∧
      (z.val < B.lo i ∨ B.hi i < z.val) := by
  have hlo := B.lo_le_hi i
  have hhi := B.hi_lt i
  have hw := B.width i
  by_cases h : 0 < B.lo i
  · refine ⟨⟨B.lo i - 1, by omega⟩, ⟨le_rfl, ?_⟩, Or.inl ?_⟩ <;> dsimp <;> omega
  · refine ⟨⟨B.hi i + 1, by omega⟩, ⟨?_, le_rfl⟩, Or.inr ?_⟩ <;> dsimp <;> omega

private theorem slabs_intersect (B : Obstacle b) {i j : Axis} (hij : i ≠ j) {u v : Fin b}
    (hu : B.lo i - 1 ≤ u.val ∧ u.val ≤ B.hi i + 1)
    (hv : B.lo j - 1 ≤ v.val ∧ v.val ≤ B.hi j + 1) :
    ∃ x, x ∈ B.slab i u ∧ x ∈ B.slab j v := by
  let x₀ : Child b := fun k ↦ ⟨B.lo k, (B.lo_le_hi k).trans_lt (B.hi_lt k)⟩
  let x := Function.update (Function.update x₀ i u) j v
  have xi : x i = u := by simp [x, Function.update_of_ne hij]
  have xj : x j = v := by simp [x]
  have hx : x ∈ B.enlarged := by
    intro k
    by_cases hki : k = i
    · subst k
      simpa [xi] using hu
    by_cases hkj : k = j
    · subst k
      simpa [xj] using hv
    · simp [x, x₀, Function.update_of_ne hki, Function.update_of_ne hkj,
        (B.lo_le_hi k).trans (Nat.le_succ _)]
  exact ⟨x, ⟨hx, xi⟩, ⟨hx, xj⟩⟩

/-- Safe endpoints of an edge that meets the obstacle lie on its outer layer. -/
theorem mem_layer_of_adj (B : Obstacle b) {x y : Child b}
    (hx : x ∉ B.cells) (hy : y ∈ B.cells) (hxy : (grid b).Adj x y) : x ∈ B.layer := by
  obtain ⟨i, hi, hother⟩ := hxy
  refine ⟨fun j ↦ ?_, hx⟩
  by_cases hj : j = i
  · subst j
    have := hy i
    omega
  · rw [hother j hj]
    have := hy j
    omega

/-- Each face slab is connected. Distinct directions have intersecting slabs;
opposite slabs on one axis can be joined through a slab on a different axis. -/
theorem exists_layer_walk (B : Obstacle b) (hb : 3 ≤ b) {x y : Child b}
    (hx : x ∈ B.layer) (hy : y ∈ B.layer) :
    ∃ p : (grid b).Walk x y, ∀ c ∈ p.support, c ∈ B.layer := by
  classical
  have hout {u : Child b} (hu : u ∈ B.layer) :
      ∃ i, (u i).val < B.lo i ∨ B.hi i < (u i).val := by
    have h := hu.2
    simp only [cells, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at h
    exact h
  obtain ⟨i, hi⟩ := hout hx
  obtain ⟨j, hj⟩ := hout hy
  have hcross {u v : Child b} {k l : Axis} (hkl : k ≠ l)
      (hu : u ∈ B.layer) (hv : v ∈ B.layer)
      (hk : (u k).val < B.lo k ∨ B.hi k < (u k).val)
      (hl : (v l).val < B.lo l ∨ B.hi l < (v l).val) :
      ∃ p : (grid b).Walk u v, ∀ c ∈ p.support, c ∈ B.layer := by
    obtain ⟨w, hw₁, hw₂⟩ := B.slabs_intersect hkl (hu.1 k) (hv.1 l)
    obtain ⟨p, hp⟩ := B.walk_in_slab ⟨hu.1, rfl⟩ hw₁
    obtain ⟨q, hq⟩ := B.walk_in_slab hw₂ ⟨hv.1, rfl⟩
    exact ⟨p.append q, walk_append_mem _ _ _ (fun c hc ↦ B.slab_subset_layer hk (hp c hc))
      (fun c hc ↦ B.slab_subset_layer hl (hq c hc))⟩
  by_cases hij : i = j
  · subst j
    obtain ⟨k, hk⟩ : ∃ k : Axis, i ≠ k := by
      by_cases h : i = 0
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, h⟩
    obtain ⟨z, hz, houter⟩ := B.available_slab hb k
    obtain ⟨w, _, hw⟩ := B.slabs_intersect hk (hx.1 i) hz
    have hwl := B.slab_subset_layer houter hw
    have hwo : (w k).val < B.lo k ∨ B.hi k < (w k).val := by simpa [hw.2] using houter
    obtain ⟨p, hp⟩ := hcross hk hx hwl hi hwo
    obtain ⟨q, hq⟩ := hcross hk.symm hwl hy hwo hj
    exact ⟨p.append q, walk_append_mem _ _ _ hp hq⟩
  · exact hcross hij hx hy hi hj

/-- Encode the clipped enlarged box by offsets in a cube of side four. -/
private def encodeEnlarged (B : Obstacle b) (c : B.enlarged) : Axis → Fin 4 := fun i ↦
  ⟨(c.val i).val - (B.lo i - 1), by have := c.property i; have := B.width i; omega⟩

private theorem encodeEnlarged_injective (B : Obstacle b) : Function.Injective B.encodeEnlarged := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hxy := congrArg (fun f : Axis → Fin 4 ↦ (f i).val) h
  change (x.val i).val - (B.lo i - 1) = (y.val i).val - (B.lo i - 1) at hxy
  have := x.property i
  have := y.property i
  omega

private def base (B : Obstacle b) : Child b :=
  fun i ↦ ⟨B.lo i, (B.lo_le_hi i).trans_lt (B.hi_lt i)⟩

private theorem base_mem_cells (B : Obstacle b) : B.base ∈ B.cells :=
  fun i ↦ ⟨le_rfl, B.lo_le_hi i⟩

private theorem base_mem_enlarged (B : Obstacle b) : B.base ∈ B.enlarged :=
  fun i ↦ ⟨Nat.sub_le _ _, (B.lo_le_hi i).trans (Nat.le_succ _)⟩

theorem card_layer (B : Obstacle b) : B.layer.ncard ≤ 63 := by
  classical
  let enc (c : B.layer) := B.encodeEnlarged ⟨c.val, c.property.1⟩
  let origin := B.encodeEnlarged ⟨B.base, B.base_mem_enlarged⟩
  have hne (c : B.layer) : enc c ≠ origin := fun h ↦
    c.property.2 (congrArg Subtype.val (B.encodeEnlarged_injective h) ▸ B.base_mem_cells)
  let f (c : B.layer) : (Finset.univ.erase origin : Finset (Axis → Fin 4)) :=
    ⟨enc c, Finset.mem_erase.mpr ⟨hne c, Finset.mem_univ _⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : B.encodeEnlarged ⟨x.val, x.property.1⟩ = B.encodeEnlarged ⟨y.val, y.property.1⟩ :=
      congrArg Subtype.val h
    exact Subtype.ext (congrArg (fun p : B.enlarged ↦ p.val) (B.encodeEnlarged_injective he))
  have hcard := Fintype.card_le_of_injective f hf
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Finset.univ.erase origin : Finset (Axis → Fin 4)) := hcard
    _ = 63 := by simp [Fintype.card_pi]

private theorem exists_short_layer_walk (B : Obstacle b) (hb : 3 ≤ b) {x y : Child b}
    (hx : x ∈ B.layer) (hy : y ∈ B.layer) :
    ∃ p : (grid b).Walk x y, p.length ≤ 63 ∧ ∀ c ∈ p.support, c ∈ B.layer := by
  classical
  obtain ⟨q, hq⟩ := B.exists_layer_walk hb hx hy
  let p := (q.toPath : (grid b).Walk x y)
  have hp : ∀ c ∈ p.support, c ∈ B.layer := fun c hc ↦ hq c (q.support_toPath_subset_support hc)
  have hcard : p.support.toFinset.card ≤ B.layer.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun c hc ↦ hp c (List.mem_toFinset.mp hc))
  rw [List.toFinset_card_of_nodup q.toPath.nodup_support, SimpleGraph.Walk.length_support] at hcard
  exact ⟨p, by dsimp [p]; have := B.card_layer; omega, hp⟩

private theorem exists_layer_child (B : Obstacle b) (hb : 3 ≤ b) : ∃ a, a ∈ B.layer := by
  obtain ⟨z, hz, hOuter⟩ := B.available_slab hb 0
  let a := Function.update B.base 0 z
  have ha : a ∈ B.slab 0 z := by
    refine ⟨fun j ↦ ?_, by simp [a]⟩
    by_cases hj : j = 0
    · subst j
      simpa [a] using hz
    · simpa [a, Function.update_of_ne hj] using B.base_mem_enlarged j
  exact ⟨a, B.slab_subset_layer hOuter ha⟩

/-- A walk between safe children can be repaired within the outer layer. A new
vertex is used only if the original walk meets the obstacle. -/
theorem exists_detoured_walk (B : Obstacle b) (hb : 3 ≤ b) {x y : Child b}
    (p : (grid b).Walk x y) (hx : x ∉ B.cells) (hy : y ∉ B.cells) :
    ∃ q : (grid b).Walk x y, q.length ≤ 63 * p.length ∧
      ∀ c ∈ q.support, c ∉ B.cells ∧
        (c ∈ p.support ∨ (c ∈ B.layer ∧ ∃ d ∈ p.support, d ∈ B.cells)) := by
  classical
  obtain ⟨a, ha⟩ := B.exists_layer_child hb
  let f (c : Child b) := if c ∈ B.cells then a else c
  have hsafe (c : Child b) : f c ∉ B.cells := by
    by_cases hc : c ∈ B.cells
    · simpa [f, hc] using ha.2
    · simp [f, hc]
  have hedge {u v : Child b} (h : (grid b).Adj u v) :
      ∃ q : (grid b).Walk (f u) (f v), q.length ≤ 63 ∧
        ∀ c ∈ q.support, c ∉ B.cells ∧
          (c = u ∨ c = v ∨ (c ∈ B.layer ∧ (u ∈ B.cells ∨ v ∈ B.cells))) := by
    have localWalk (hHit : u ∈ B.cells ∨ v ∈ B.cells)
        (hu : f u ∈ B.layer) (hv : f v ∈ B.layer) :
        ∃ q : (grid b).Walk (f u) (f v), q.length ≤ 63 ∧
          ∀ c ∈ q.support, c ∉ B.cells ∧
            (c = u ∨ c = v ∨ (c ∈ B.layer ∧ (u ∈ B.cells ∨ v ∈ B.cells))) := by
      obtain ⟨q, hq, hl⟩ := B.exists_short_layer_walk hb hu hv
      exact ⟨q, hq, fun c hc ↦ ⟨(hl c hc).2, Or.inr (Or.inr ⟨hl c hc, hHit⟩)⟩⟩
    by_cases hu : u ∈ B.cells
    · by_cases hv : v ∈ B.cells
      · exact localWalk (Or.inl hu) (by simpa [f, hu] using ha) (by simpa [f, hv] using ha)
      · exact localWalk (Or.inl hu) (by simpa [f, hu] using ha)
          (by simpa [f, hv] using B.mem_layer_of_adj hv hu h.symm)
    · by_cases hv : v ∈ B.cells
      · exact localWalk (Or.inr hv) (by simpa [f, hu] using B.mem_layer_of_adj hu hv h)
          (by simpa [f, hv] using ha)
      · have hfu : f u = u := by simp [f, hu]
        have hfv : f v = v := by simp [f, hv]
        rw [hfu, hfv]
        refine ⟨.cons h .nil, by simp, ?_⟩
        intro c hc
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨hu, Or.inl rfl⟩
        · exact ⟨hv, Or.inr (Or.inl rfl)⟩
  have liftWalk {u v : Child b} (r : (grid b).Walk u v) :
      ∃ q : (grid b).Walk (f u) (f v), q.length ≤ 63 * r.length ∧
        ∀ c ∈ q.support, c ∉ B.cells ∧
          (c ∈ r.support ∨ (c ∈ B.layer ∧ ∃ d ∈ r.support, d ∈ B.cells)) := by
    induction r with
    | @nil u =>
      refine ⟨.nil, by simp, ?_⟩
      intro c hc
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc ⊢
      subst c
      refine ⟨hsafe _, ?_⟩
      by_cases hu : u ∈ B.cells
      · exact Or.inr ⟨by simpa [f, hu] using ha, u, rfl, hu⟩
      · exact Or.inl (by simp [f, hu])
    | @cons u v w h r ih =>
      obtain ⟨s, hsn, hs⟩ := hedge h
      obtain ⟨t, htn, ht⟩ := ih
      refine ⟨s.append t, by simp [Nat.mul_add]; omega, ?_⟩
      intro c hc
      rcases (SimpleGraph.Walk.mem_support_append_iff s t).mp hc with hc | hc
      · obtain ⟨hcSafe, rfl | rfl | ⟨hcLayer, hHit⟩⟩ := hs c hc
        · exact ⟨hcSafe, Or.inl (by simp)⟩
        · exact ⟨hcSafe, Or.inl (by simp)⟩
        · refine ⟨hcSafe, Or.inr ⟨hcLayer, ?_⟩⟩
          rcases hHit with hu | hv
          · exact ⟨u, by simp, hu⟩
          · exact ⟨v, by simp, hv⟩
      · obtain ⟨hcSafe, hcSupport | ⟨hcLayer, d, hdSupport, hdBad⟩⟩ := ht c hc
        · exact ⟨hcSafe, Or.inl (by simp [hcSupport])⟩
        · exact ⟨hcSafe, Or.inr ⟨hcLayer, d, by simp [hdSupport], hdBad⟩⟩
  have hfx : f x = x := by simp [f, hx]
  have hfy : f y = y := by simp [f, hy]
  have hq := liftWalk p
  rw [hfx, hfy] at hq
  exact hq

/-- Every cell in the detour layer is within two steps in each coordinate of
every cell of the obstacle. -/
theorem layer_dist_le_two (B : Obstacle b) {c d : Child b}
    (hc : c ∈ B.layer) (hd : d ∈ B.cells) (i : Axis) : Nat.dist (c i).val (d i).val ≤ 2 := by
  have := hc.1 i
  have := hd i
  have := B.width i
  rw [Nat.dist]
  omega

end Obstacle
end BoseEinstein.GoodSiteRouting

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Directed rings and strings in a finite partial matching

A matching joins the terminal end of one segment to the initial end of
another. Each segment has at most one successor and at most one predecessor.
Following the matching forward from any segment either returns to it or
terminates. In the terminating case, following backward also terminates.
-/

namespace BoseEinstein.MarkedSegment

/-- A partial matching of outgoing to incoming ends on the same labels. -/
structure PartialMatching (ι : Type*) where
  next : ι → Option ι
  unique_prev : ∀ ⦃a b y⦄, next a = some y → next b = some y → a = b

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

/-- Extend the successors to an absorbing missing label. -/
def advance : Option ι → Option ι
  | none => none
  | some x => M.next x

@[simp] theorem advance_none : M.advance none = none := rfl

@[simp] theorem advance_some (x : ι) : M.advance (some x) = M.next x := rfl

/-- The endpoint obtained by following `n` matched links. -/
def orbit (n : ℕ) (x : ι) : Option ι :=
  M.advance^[n] (some x)

@[simp] theorem orbit_zero (x : ι) : M.orbit 0 x = some x := rfl

theorem orbit_succ (n : ℕ) (x : ι) :
    M.orbit (n + 1) x = M.advance (M.orbit n x) :=
  Function.iterate_succ_apply' _ _ _

theorem orbit_add (m n : ℕ) (x : ι) :
    M.orbit (m + n) x = M.advance^[n] (M.orbit m x) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem orbit_add_of_some {m : ℕ} {x y : ι} (h : M.orbit m x = some y) (n : ℕ) :
    M.orbit (m + n) x = M.orbit n y := by
  rw [M.orbit_add, h]
  rfl

@[simp]
theorem iterate_advance_none (n : ℕ) : M.advance^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, advance_none]

theorem orbit_add_of_none {m : ℕ} {x : ι} (h : M.orbit m x = none) (n : ℕ) :
    M.orbit (m + n) x = none := by
  rw [M.orbit_add, h, M.iterate_advance_none]

private theorem eq_of_advance_eq_some {u v : Option ι} {y : ι}
    (hu : M.advance u = some y) (hv : M.advance v = some y) : u = v := by
  cases u with
  | none => simp at hu
  | some a =>
    cases v with
    | none => simp at hv
    | some b => exact congrArg some (M.unique_prev hu hv)

/-- Paths ending at the same label can be cancelled backward through
any common number of matched links. -/
theorem eq_of_iterate_advance_eq_some {n : ℕ} {u v : Option ι} {y : ι}
    (hu : M.advance^[n] u = some y) (hv : M.advance^[n] v = some y) : u = v := by
  induction n generalizing y with
  | zero => exact hu.trans hv.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hu hv
    have he := M.eq_of_advance_eq_some hu hv
    cases h : M.advance^[n] u with
    | none => rw [h] at hu; simp at hu
    | some z => exact ih h (he.symm.trans h)

/-- Revisiting a matched label forces a return to the initial label. -/
theorem orbit_return_of_collision {i j : ℕ} {x y : ι} (hij : i ≤ j)
    (hi : M.orbit i x = some y) (hj : M.orbit j x = some y) :
    M.orbit (j - i) x = some x := by
  have he : (j - i) + i = j := Nat.sub_add_cancel hij
  rw [← he, M.orbit_add] at hj
  exact M.eq_of_iterate_advance_eq_some hj hi

/-- In a finite matching, a forward orbit either stops or returns to
its start after a positive number of steps. -/
theorem exists_none_or_return [Finite ι] (x : ι) :
    (∃ n, M.orbit n x = none) ∨ ∃ n, 0 < n ∧ M.orbit n x = some x := by
  classical
  by_cases h : ∃ n, M.orbit n x = none
  · exact Or.inl h
  · right
    have hs (n : ℕ) : ∃ y, M.orbit n x = some y := by
      cases hy : M.orbit n x with
      | none => exact (h ⟨n, hy⟩).elim
      | some y => exact ⟨y, rfl⟩
    choose y hy using hs
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite y
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
      exact M.orbit_return_of_collision hij.le (hy i) (he ▸ hy j)
    · refine ⟨i - j, Nat.sub_pos_of_lt hji, ?_⟩
      exact M.orbit_return_of_collision hji.le (hy j) (he ▸ hy i)

/-- When a forward orbit stops, the last attained label has no successor. -/
theorem exists_terminal_of_exists_none {x : ι} (h : ∃ n, M.orbit n x = none) :
    ∃ n y, M.orbit n x = some y ∧ M.next y = none := by
  classical
  let t := Nat.find h
  have ht : M.orbit t x = none := Nat.find_spec h
  have htpos : 0 < t := by
    by_contra! hn
    have ht0 : t = 0 := by omega
    simp [ht0] at ht
  have htstep : t - 1 + 1 = t := Nat.sub_add_cancel htpos
  have hbefore : M.orbit (t - 1) x ≠ none :=
    Nat.find_min h (by omega)
  cases hy : M.orbit (t - 1) x with
  | none => exact (hbefore hy).elim
  | some y =>
    refine ⟨t - 1, y, hy, ?_⟩
    rw [← htstep, M.orbit_succ, hy, advance_some] at ht
    exact ht

private noncomputable def previous (y : ι) : Option ι := by
  classical
  exact if h : ∃ x, M.next x = some y then some (Classical.choose h) else none

private theorem previous_eq_some_iff {x y : ι} :
    M.previous y = some x ↔ M.next x = some y := by
  classical
  unfold previous
  split
  · rename_i h
    constructor
    · intro he
      cases he
      exact Classical.choose_spec h
    · intro hx
      rw [M.unique_prev (Classical.choose_spec h) hx]
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hx
      exact (h ⟨x, hx⟩).elim

/-- The reverse matching follows the unique predecessor when there is one. -/
noncomputable def reverse : PartialMatching ι := by
  refine ⟨M.previous, ?_⟩
  intro a b y ha hb
  exact Option.some.inj ((M.previous_eq_some_iff.mp ha).symm.trans (M.previous_eq_some_iff.mp hb))

@[simp]
theorem reverse_next_eq_some_iff {x y : ι} :
    M.reverse.next y = some x ↔ M.next x = some y :=
  M.previous_eq_some_iff

private theorem eq_of_next_eq {M N : PartialMatching ι} (h : M.next = N.next) : M = N := by
  cases M
  cases N
  cases h
  rfl

@[simp]
theorem reverse_reverse : M.reverse.reverse = M := by
  apply eq_of_next_eq
  funext x
  cases h : M.next x with
  | none =>
    cases hn : M.reverse.reverse.next x with
    | none => rfl
    | some y =>
      rw [reverse_next_eq_some_iff, reverse_next_eq_some_iff, h] at hn
      contradiction
  | some y =>
    rw [reverse_next_eq_some_iff, reverse_next_eq_some_iff]
    exact h

/-- Every forward path reverses by traversing the same links in reverse order. -/
theorem reversed_orbit_of_orbit {n : ℕ} {x y : ι} (h : M.orbit n x = some y) :
    M.reverse.orbit n y = some x := by
  induction n generalizing y with
  | zero =>
    simpa using h.symm
  | succ n ih =>
    rw [M.orbit_succ] at h
    cases hz : M.orbit n x with
    | none => simp [hz] at h
    | some z =>
      have hy : M.next z = some y := by simpa [hz] using h
      have hrev : M.reverse.orbit 1 y = some z := by
        rw [M.reverse.orbit_succ, orbit_zero, advance_some, reverse_next_eq_some_iff]
        exact hy
      rw [Nat.add_comm, M.reverse.orbit_add_of_some hrev]
      exact ih hz

/-- Forward and reverse traversal give the same path with exchanged endpoints. -/
theorem reverse_orbit_eq_some_iff {n : ℕ} {x y : ι} :
    M.reverse.orbit n y = some x ↔ M.orbit n x = some y :=
  ⟨fun h ↦ by simpa using M.reverse.reversed_orbit_of_orbit h,
    M.reversed_orbit_of_orbit⟩

/-- Every label belongs to a directed ring or a directed string. The
string starts at a vertex with no incoming match, passes through the
specified label, and ends at a vertex with no outgoing match. -/
theorem exists_ring_or_string [Finite ι] (x : ι) :
    (∃ n, 0 < n ∧ M.orbit n x = some x) ∨
      ∃ i j first last, (∀ a, M.next a ≠ some first) ∧ M.next last = none ∧
        M.orbit i first = some x ∧ M.orbit j x = some last := by
  by_cases hr : ∃ n, 0 < n ∧ M.orbit n x = some x
  · exact Or.inl hr
  · right
    have hf : ∃ n, M.orbit n x = none := (M.exists_none_or_return x).resolve_right hr
    have hb : ∃ n, M.reverse.orbit n x = none :=
      (M.reverse.exists_none_or_return x).resolve_right fun ⟨n, hn, h⟩ ↦
        hr ⟨n, hn, M.reverse_orbit_eq_some_iff.mp h⟩
    obtain ⟨j, last, hj, hlast⟩ := M.exists_terminal_of_exists_none hf
    obtain ⟨i, first, hi, hfirst⟩ := M.reverse.exists_terminal_of_exists_none hb
    refine ⟨i, j, first, last, ?_, hlast, M.reverse_orbit_eq_some_iff.mp hi, hj⟩
    intro a ha
    rw [← M.reverse_next_eq_some_iff, hfirst] at ha
    contradiction

/-- Directed reachability along the matching. -/
def Reaches (x y : ι) : Prop := ∃ n, M.orbit n x = some y

theorem reaches_trans {x y z : ι} (hxy : M.Reaches x y) (hyz : M.Reaches y z) :
    M.Reaches x z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  exact ⟨i + j, (M.orbit_add_of_some hi j).trans hj⟩

private theorem comparable_of_common_start {x y z : ι}
    (hxy : M.Reaches x y) (hxz : M.Reaches x z) : M.Reaches y z ∨ M.Reaches z y := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hxz
  obtain hij | hji := le_total i j
  · have he : i + (j - i) = j := Nat.add_sub_of_le hij
    rw [← he, M.orbit_add_of_some hi] at hj
    exact Or.inl ⟨j - i, hj⟩
  · have he : j + (i - j) = i := Nat.add_sub_of_le hji
    rw [← he, M.orbit_add_of_some hj] at hi
    exact Or.inr ⟨i - j, hi⟩

private theorem comparable_of_common_end {x y z : ι}
    (hxz : M.Reaches x z) (hyz : M.Reaches y z) : M.Reaches x y ∨ M.Reaches y x := by
  obtain ⟨i, hi⟩ := hxz
  obtain ⟨j, hj⟩ := hyz
  obtain hij | hji := le_total i j
  · have he : (j - i) + i = j := Nat.sub_add_cancel hij
    rw [← he, M.orbit_add] at hj
    exact Or.inr ⟨j - i, M.eq_of_iterate_advance_eq_some hj hi⟩
  · have he : (i - j) + j = i := Nat.sub_add_cancel hji
    rw [← he, M.orbit_add] at hi
    exact Or.inl ⟨i - j, M.eq_of_iterate_advance_eq_some hi hj⟩

/-- The unoriented component relation of the matching. With a unique
successor and predecessor, any undirected path can connect only labels
that are already comparable by directed reachability. -/
def SameComponent (x y : ι) : Prop := M.Reaches x y ∨ M.Reaches y x

theorem sameComponent_equivalence : Equivalence M.SameComponent where
  refl x := Or.inl ⟨0, M.orbit_zero x⟩
  symm h := h.symm
  trans h₁ h₂ := by
    rcases h₁ with hxy | hyx <;> rcases h₂ with hyz | hzy
    · exact Or.inl (M.reaches_trans hxy hyz)
    · exact M.comparable_of_common_end hxy hzy
    · exact M.comparable_of_common_start hyx hyz
    · exact Or.inr (M.reaches_trans hzy hyx)

private theorem eq_of_reaches_first {x first : ι}
    (hfirst : ∀ a, M.next a ≠ some first) (hx : M.Reaches x first) : x = first := by
  obtain ⟨n, hn⟩ := hx
  cases n with
  | zero => exact Option.some.inj hn
  | succ n =>
    rw [M.orbit_succ] at hn
    cases h : M.orbit n x with
    | none => simp [h] at hn
    | some y => exact (hfirst y (by simpa [h] using hn)).elim

/-- All labels in a string component occur on the path from its
first label to its last label. No labels beyond the terminal cut
contribute to its component. -/
theorem sameComponent_iff_on_string {first last z : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) :
    M.SameComponent first z ↔ ∃ i ≤ n, M.orbit i first = some z := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : M.Reaches first z := h.elim id fun hz ↦ by
      rw [M.eq_of_reaches_first hfirst hz]
      exact ⟨0, M.orbit_zero first⟩
    refine ⟨i, ?_, hi⟩
    by_contra! hni
    have hn : M.orbit (n + 1) first = none := by
      rw [M.orbit_succ, hpath, M.advance_some, hlast]
    have he : (n + 1) + (i - (n + 1)) = i := Nat.add_sub_of_le hni
    rw [← he, M.orbit_add_of_none hn] at hi
    contradiction
  · rintro ⟨i, _, hi⟩
    exact Or.inl ⟨i, hi⟩

/-- A string cannot revisit a label, since a return would give an
incoming match at its first label. -/
theorem string_index_eq_of_orbit_eq {first z : ι} {i j : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first)
    (hi : M.orbit i first = some z) (hj : M.orbit j first = some z) : i = j := by
  have noReturn (n : ℕ) (hn : 0 < n) : M.orbit n first ≠ some first := by
    intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [M.orbit_succ] at h
    cases hk : M.orbit k first with
    | none => simp [hk] at h
    | some a => exact hfirst a (by simpa [hk] using h)
  obtain hij | hji := le_total i j
  · by_contra! hne
    exact noReturn (j - i) (by omega) (M.orbit_return_of_collision hij hi hj)
  · by_contra! hne
    exact noReturn (i - j) (by omega) (M.orbit_return_of_collision hji hj hi)

private theorem orbit_mul_of_return {root : ι} {p : ℕ} (h : M.orbit p root = some root)
    (n : ℕ) : M.orbit (n * p) root = some root := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, M.orbit_add_of_some ih, h]

/-- Every label in a ring component is reached inside one circuit
starting at the root. A ring may be traversed from any of its labels. -/
theorem sameComponent_iff_on_ring {root z : ι} {p : ℕ} (hp : 0 < p)
    (hpath : M.orbit p root = some root) :
    M.SameComponent root z ↔ ∃ i < p, M.orbit i root = some z := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : M.Reaches root z := h.elim id fun ⟨i, hi⟩ ↦ by
      have hip : i ≤ i * p := by simpa using Nat.mul_le_mul_left i hp
      have he : (i * p - i) + i = i * p := Nat.sub_add_cancel hip
      have hloop := M.orbit_mul_of_return hpath i
      rw [← he, M.orbit_add] at hloop
      exact ⟨i * p - i, M.eq_of_iterate_advance_eq_some hloop hi⟩
    refine ⟨i % p, Nat.mod_lt _ hp, ?_⟩
    have he : (i / p) * p + i % p = i := by
      rw [Nat.mul_comm (i / p), Nat.add_comm, Nat.mod_add_div]
    rw [← he, M.orbit_add_of_some (M.orbit_mul_of_return hpath (i / p))] at hi
    exact hi
  · rintro ⟨i, _, hi⟩
    exact Or.inl ⟨i, hi⟩

private theorem exists_orbit_of_le {first last : ι} {i n : ℕ} (hi : i ≤ n)
    (hpath : M.orbit n first = some last) : ∃ y, M.orbit i first = some y := by
  cases hx : M.orbit i first with
  | none =>
    have he : i + (n - i) = n := Nat.add_sub_of_le hi
    rw [← he, M.orbit_add_of_none hx] at hpath
    contradiction
  | some y => exact ⟨y, rfl⟩

private theorem component_card_of_orbit {first : ι} {n : ℕ}
    (hexists : ∀ i : Fin n, ∃ y, M.orbit i first = some y)
    (hunique : ∀ (i j : Fin n) (y : ι),
      M.orbit i first = some y → M.orbit j first = some y → i = j)
    (hcover : ∀ y, M.SameComponent first y ↔ ∃ i : Fin n, M.orbit i first = some y) :
    Nat.card {y // M.SameComponent first y} = n := by
  classical
  choose f hf using hexists
  let F (i : Fin n) : {y // M.SameComponent first y} := ⟨f i, (hcover (f i)).mpr ⟨i, hf i⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j he
      have heq : f i = f j := congrArg Subtype.val he
      exact hunique i j (f j) (heq ▸ hf i) (hf j)
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := (hcover y).mp hy
      exact ⟨i, Subtype.ext (Option.some.inj ((hf i).symm.trans hi))⟩
  rw [Nat.card_congr (Equiv.ofBijective F hF).symm, Nat.card_fin]

/-- A string of `n` matched links contains exactly `n + 1` segment
labels. Its first label fixes the ordering of all its segments. -/
theorem card_string_component {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) :
    Nat.card {y // M.SameComponent first y} = n + 1 := by
  apply M.component_card_of_orbit
  · intro i
    exact M.exists_orbit_of_le (Nat.lt_succ_iff.mp i.isLt) hpath
  · intro i j _ hi hj
    exact Fin.ext (M.string_index_eq_of_orbit_eq hfirst hi hj)
  · intro y
    rw [M.sameComponent_iff_on_string hfirst hlast hpath]
    constructor
    · rintro ⟨i, hi, hy⟩
      exact ⟨⟨i, Nat.lt_succ_iff.mpr hi⟩, hy⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hi⟩

/-- The first positive return length of a ring is the number of
possible root labels. This gives the factor for changing from rooted
to unrooted rings. -/
theorem exists_ring_period_eq_card_component {root : ι}
    (h : ∃ p, 0 < p ∧ M.orbit p root = some root) :
    ∃ p, 0 < p ∧ M.orbit p root = some root ∧
      (∀ q, 0 < q → M.orbit q root = some root → p ≤ q) ∧
      Nat.card {y // M.SameComponent root y} = p := by
  classical
  let p := Nat.find h
  have hp : 0 < p ∧ M.orbit p root = some root := Nat.find_spec h
  have hmin (q : ℕ) (hq : 0 < q) (hpath : M.orbit q root = some root) : p ≤ q :=
    Nat.find_min' h ⟨hq, hpath⟩
  refine ⟨p, hp.1, hp.2, hmin, ?_⟩
  apply M.component_card_of_orbit
  · intro i
    exact M.exists_orbit_of_le i.isLt.le hp.2
  · intro i j y hi hj
    by_cases hij : i.val ≤ j.val
    · suffices i.val = j.val from Fin.ext this
      by_contra! hne
      have hge := hmin (j.val - i.val) (by omega) (M.orbit_return_of_collision hij hi hj)
      have hjp := j.isLt
      omega
    · suffices i.val = j.val from Fin.ext this
      have hji : j.val ≤ i.val := by omega
      have hge := hmin (i.val - j.val) (by omega) (M.orbit_return_of_collision hji hj hi)
      have hip := i.isLt
      omega
  · intro y
    rw [M.sameComponent_iff_on_ring hp.1 hp.2]
    constructor
    · rintro ⟨i, hi, hy⟩
      exact ⟨⟨i, hi⟩, hy⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, i.isLt, hi⟩

end PartialMatching
end BoseEinstein.MarkedSegment

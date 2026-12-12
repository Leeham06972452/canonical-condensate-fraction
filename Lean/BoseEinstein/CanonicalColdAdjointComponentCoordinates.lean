import BoseEinstein.CanonicalColdAdjointEmbedding
import BoseEinstein.MarkedSegmentMatching

/-! # The physical matching of an anti-normal embedding -/

namespace BoseEinstein.MarkedSegment

noncomputable section

/-- Every added coordinate has one outgoing edge to its embedded
image. Original bath coordinates have no outgoing edge. -/
def coldAdjointEmbeddingMatching (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    PartialMatching (Fin (m + k)) where
  next := Fin.addCases (fun _ ↦ none) (fun i ↦ some (e i))
  unique_prev := by
    intro x y z
    refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) x
    · simp only [Fin.addCases_left, reduceCtorEq, false_implies]
    · refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun l ↦ ?_) y
      · simp only [Fin.addCases_right, Fin.addCases_left, reduceCtorEq]
        exact fun _ h ↦ h.elim
      · simp only [Fin.addCases_right, Option.some.injEq]
        intro hi hl
        exact congrArg (Fin.natAdd m) (e.injective (hi.trans hl.symm))

@[simp] theorem coldAdjointEmbeddingMatching_bath (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (j : Fin m) :
    (coldAdjointEmbeddingMatching m k e).next (Fin.castAdd k j) = none := by
  simp only [coldAdjointEmbeddingMatching, Fin.addCases_left]

@[simp] theorem coldAdjointEmbeddingMatching_mark (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (i : Fin k) :
    (coldAdjointEmbeddingMatching m k e).next (Fin.natAdd m i) = some (e i) := by
  simp only [coldAdjointEmbeddingMatching, Fin.addCases_right]

theorem coldAdjointEmbeddingMatching_next_none_iff (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (x : Fin (m + k)) :
    (coldAdjointEmbeddingMatching m k e).next x = none ↔ ∃ j : Fin m, Fin.castAdd k j = x := by
  refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) x
  · simp only [coldAdjointEmbeddingMatching_bath, true_iff]
    exact ⟨j, rfl⟩
  · rw [coldAdjointEmbeddingMatching_mark]
    constructor
    · simp
    · rintro ⟨j, hj⟩
      have h₁ : (Fin.castAdd k j).val < m := j.isLt
      have h₂ : m ≤ (Fin.natAdd m i).val := Nat.le_add_right _ _
      rw [hj] at h₁
      omega

theorem coldAdjointEmbeddingMatching_noIncoming_iff (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (x : Fin (m + k)) :
    (∀ a, (coldAdjointEmbeddingMatching m k e).next a ≠ some x) ↔ x ∉ Set.range e := by
  constructor
  · intro h hx
    obtain ⟨i, rfl⟩ := hx
    exact h (Fin.natAdd m i) (coldAdjointEmbeddingMatching_mark m k e i)
  · intro h a
    refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) a
    · rw [coldAdjointEmbeddingMatching_bath]
      intro h₀
      cases h₀
    · rw [coldAdjointEmbeddingMatching_mark]
      exact fun hi ↦ h ⟨i, Option.some.inj hi⟩

/-- A string starts in the relabelled bath and terminates in the
original bath. A one-vertex component belongs to both. -/
theorem coldAdjointEmbeddingMatching_string_endpoints {m k : ℕ} (e : Fin k ↪ Fin (m + k))
    {first last : Fin (m + k)}
    (hfirst : ∀ a, (coldAdjointEmbeddingMatching m k e).next a ≠ some first)
    (hlast : (coldAdjointEmbeddingMatching m k e).next last = none) :
    first ∉ Set.range e ∧ ∃ j : Fin m, Fin.castAdd k j = last :=
  ⟨(coldAdjointEmbeddingMatching_noIncoming_iff m k e first).mp hfirst,
    (coldAdjointEmbeddingMatching_next_none_iff m k e last).mp hlast⟩

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

/-- Read the vertex at a given distance from the first vertex. -/
def orbitVertex (first : ι) (i : ℕ) : ι := (M.orbit i first).getD first

theorem orbitVertex_spec {first last : ι} {i n : ℕ} (hi : i ≤ n)
    (hpath : M.orbit n first = some last) :
    M.orbit i first = some (M.orbitVertex first i) := by
  cases h : M.orbit i first with
  | none =>
    have he : i + (n - i) = n := Nat.add_sub_of_le hi
    rw [← he, M.orbit_add_of_none h] at hpath
    contradiction
  | some x => simp only [orbitVertex, h, Option.getD_some]

theorem next_orbitVertex {first last : ι} {i n : ℕ} (hi : i < n)
    (hpath : M.orbit n first = some last) :
    M.next (M.orbitVertex first i) = some (M.orbitVertex first (i + 1)) := by
  have hNext := M.orbitVertex_spec (Nat.succ_le_of_lt hi) hpath
  rwa [M.orbit_succ, M.orbitVertex_spec hi.le hpath, advance_some] at hNext

/-- A string component is indexed by traversal from its unique first
vertex through its terminal vertex. -/
def stringComponentEquiv {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) :
    Fin (n + 1) ≃ {x // M.SameComponent first x} :=
  Equiv.ofBijective (fun i ↦ ⟨M.orbitVertex first i,
    Or.inl ⟨i, M.orbitVertex_spec (Nat.lt_succ_iff.mp i.isLt) hpath⟩⟩) (by
    constructor
    · intro i j hij
      have hi := M.orbitVertex_spec (Nat.lt_succ_iff.mp i.isLt) hpath
      have hj := M.orbitVertex_spec (Nat.lt_succ_iff.mp j.isLt) hpath
      have he : M.orbitVertex first i = M.orbitVertex first j := congrArg Subtype.val hij
      exact Fin.ext (M.string_index_eq_of_orbit_eq hfirst (he ▸ hi) hj)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, he⟩ := (M.sameComponent_iff_on_string hfirst hlast hpath).mp hx
      refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, Subtype.ext ?_⟩
      exact Option.some.inj ((M.orbitVertex_spec hi hpath).symm.trans he))

@[simp] theorem stringComponentEquiv_apply {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) (i : Fin (n + 1)) :
    (M.stringComponentEquiv hfirst hlast hpath i).val = M.orbitVertex first i := rfl

theorem stringComponentEquiv_edge {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last) (i : Fin n) :
    M.next (M.stringComponentEquiv hfirst hlast hpath i.castSucc).val =
      some (M.stringComponentEquiv hfirst hlast hpath i.succ).val :=
  M.next_orbitVertex i.isLt hpath

/-- A rooted ring component is indexed by one period from its root. -/
def ringComponentEquiv {root : ι} {p : ℕ} (hp : 0 < p)
    (hpath : M.orbit p root = some root) (hmin : ∀ d, 0 < d → M.orbit d root = some root → p ≤ d) :
    Fin p ≃ {x // M.SameComponent root x} :=
  Equiv.ofBijective (fun i ↦ ⟨M.orbitVertex root i, Or.inl ⟨i, M.orbitVertex_spec i.isLt.le hpath⟩⟩) (by
    constructor
    · intro i j hij
      have hi := M.orbitVertex_spec i.isLt.le hpath
      have hj := M.orbitVertex_spec j.isLt.le hpath
      have he : M.orbitVertex root i = M.orbitVertex root j := congrArg Subtype.val hij
      rw [he] at hi
      apply Fin.ext
      by_cases hij : i.val ≤ j.val
      · by_contra! hne
        have hle := hmin (j.val - i.val) (by omega) (M.orbit_return_of_collision hij hi hj)
        have hjp := j.isLt
        omega
      · by_contra! hne
        have hji : j.val ≤ i.val := by omega
        have hle := hmin (i.val - j.val) (by omega) (M.orbit_return_of_collision hji hj hi)
        have hip := i.isLt
        omega
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, he⟩ := (M.sameComponent_iff_on_ring hp hpath).mp hx
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      exact Option.some.inj ((M.orbitVertex_spec hi.le hpath).symm.trans he))

@[simp] theorem ringComponentEquiv_apply {root : ι} {p : ℕ} (hp : 0 < p)
    (hpath : M.orbit p root = some root) (hmin : ∀ d, 0 < d → M.orbit d root = some root → p ≤ d)
    (i : Fin p) : (M.ringComponentEquiv hp hpath hmin i).val = M.orbitVertex root i := rfl

theorem ringComponentEquiv_edge {root : ι} {n : ℕ}
    (hpath : M.orbit (n + 1) root = some root)
    (hmin : ∀ d, 0 < d → M.orbit d root = some root → n + 1 ≤ d) (i : Fin (n + 1)) :
    M.next (M.ringComponentEquiv (Nat.zero_lt_succ _) hpath hmin i).val =
      some (M.ringComponentEquiv (Nat.zero_lt_succ _) hpath hmin (finRotate (n + 1) i)).val := by
  simp only [ringComponentEquiv_apply]
  rw [M.next_orbitVertex i.isLt hpath]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finRotate_last]
    simp only [Fin.val_last, Fin.val_zero, orbitVertex, hpath, orbit_zero, Option.getD_some]
  · exact congrArg (fun index : ℕ ↦ some (M.orbitVertex root index))
      (congrArg Fin.val (show finRotate (n + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt)).symm

end PartialMatching

end
end BoseEinstein.MarkedSegment

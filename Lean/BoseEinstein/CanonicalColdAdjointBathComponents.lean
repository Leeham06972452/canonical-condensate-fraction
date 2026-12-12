import BoseEinstein.CanonicalColdGramGraphFactorization

/-! # Both physical bath arrays use the same open components -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set OAI.HardSphere

noncomputable section

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

private theorem reaches_of_terminal {x y : ι} (hx : M.next x = none) (h : M.Reaches x y) : x = y := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact Option.some.inj hn
  | succ n =>
    have h₁ : M.orbit 1 x = none := by rw [show 1 = 0 + 1 from rfl, M.orbit_succ, M.orbit_zero, M.advance_some, hx]
    rw [show n + 1 = 1 + n from Nat.add_comm n 1, M.orbit_add_of_none h₁] at hn
    cases hn

theorem distinct_component_of_distinct_terminals {x y : ι} (hx : M.next x = none) (hy : M.next y = none)
    (h : M.componentOf x = M.componentOf y) : x = y := by
  have hxy : M.SameComponent x y := Quotient.exact h
  exact hxy.elim (M.reaches_of_terminal hx) (fun h' ↦ (M.reaches_of_terminal hy h').symm)

private theorem reaches_initial {x y : ι} (hy : ∀ a, M.next a ≠ some y) (h : M.Reaches x y) : x = y := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact Option.some.inj hn
  | succ n =>
    rw [M.orbit_succ] at hn
    cases hn' : M.orbit n x with
    | none => rw [hn', M.advance_none] at hn; cases hn
    | some a =>
      rw [hn', M.advance_some] at hn
      exact (hy a hn).elim

theorem distinct_component_of_distinct_initials {x y : ι}
    (hx : ∀ a, M.next a ≠ some x) (hy : ∀ a, M.next a ≠ some y)
    (h : M.componentOf x = M.componentOf y) : x = y := by
  have hxy : M.SameComponent x y := Quotient.exact h
  exact hxy.elim (M.reaches_initial hy) (fun h' ↦ (M.reaches_initial hx h').symm)

/-- The components with a terminal vertex, including the isolated bath
coordinates. Every such component also has one initial vertex. -/
def OpenComponents := {c : M.Components // ∃ x, M.componentOf x = c ∧ M.next x = none}

theorem exists_initial_of_openComponent [Finite ι] (c : M.OpenComponents) :
    ∃ x, M.componentOf x = c.val ∧ ∀ a, M.next a ≠ some x := by
  obtain ⟨y, hyc, hy⟩ := c.property
  have hPath := M.exists_ring_or_string y
  rcases hPath with ⟨n, hn, hret⟩ | ⟨i, j, first, last, hfirst, hlast, hi, hj⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h₁ : M.orbit 1 y = none := by rw [show 1 = 0 + 1 from rfl, M.orbit_succ, M.orbit_zero, M.advance_some, hy]
    change M.orbit (d + 1) y = some y at hret
    rw [show d + 1 = 1 + d from Nat.add_comm d 1, M.orbit_add_of_none h₁] at hret
    cases hret
  · exact ⟨first, (Quotient.sound (Or.inl ⟨i, hi⟩)).trans hyc, hfirst⟩

theorem exists_terminal_of_initial [Finite ι] {first : ι} (hfirst : ∀ a, M.next a ≠ some first) :
    ∃ last, M.componentOf first = M.componentOf last ∧ M.next last = none := by
  have hPath := M.exists_ring_or_string first
  rcases hPath with ⟨n, hn, hret⟩ | ⟨i, j, x, last, hx, hlast, hi, hj⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [M.orbit_succ] at hret
    cases hd : M.orbit d first with
    | none => rw [hd, M.advance_none] at hret; cases hret
    | some a =>
      rw [hd, M.advance_some] at hret
      exact (hfirst a hret).elim
  · exact ⟨last, Quotient.sound (Or.inl ⟨j, hj⟩), hlast⟩

end PartialMatching

/-- The complement of the embedded added labels is exactly the image
of the original bath labels under a completion. -/
theorem coldMarkedEmbeddingCompletion_bath_range_iff (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (x : Fin (m + k)) :
    x ∉ Set.range e ↔ ∃ j : Fin m, coldMarkedEmbeddingCompletion m k e (Fin.castAdd k j) = x := by
  let σ := coldMarkedEmbeddingCompletion m k e
  constructor
  · intro h
    obtain ⟨y, eY⟩ := σ.surjective x
    revert eY
    refine Fin.addCases (m := m) (n := k) (fun j ↦ ?_) (fun i ↦ ?_) y
    · exact fun hj ↦ ⟨j, hj⟩
    · intro hi
      exact (h ⟨i, (coldMarkedEmbeddingCompletion_apply m k e i).symm.trans hi⟩).elim
  · rintro ⟨j, hj⟩ ⟨i, hi⟩
    have hEq : Fin.castAdd k j = Fin.natAdd m i := σ.injective
      (hj.trans (hi.symm.trans (coldMarkedEmbeddingCompletion_apply m k e i).symm))
    have hjm : (Fin.castAdd k j).val < m := j.isLt
    have him : m ≤ (Fin.natAdd m i).val := Nat.le_add_right _ _
    rw [hEq] at hjm
    omega

/-- The original bath labels enumerate the open components by their
terminal vertices. -/
def coldAdjointLeftBathComponents (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Fin m ≃ (coldAdjointEmbeddingMatching m k e).OpenComponents := by
  let M := coldAdjointEmbeddingMatching m k e
  refine Equiv.ofBijective (fun j ↦ ⟨M.componentOf (Fin.castAdd k j),
    ⟨Fin.castAdd k j, rfl, coldAdjointEmbeddingMatching_bath m k e j⟩⟩) ⟨?_, ?_⟩
  · intro i j h
    apply Fin.castAdd_injective m k
    exact M.distinct_component_of_distinct_terminals
      (coldAdjointEmbeddingMatching_bath m k e i) (coldAdjointEmbeddingMatching_bath m k e j)
      (congrArg Subtype.val h)
  · rintro ⟨c, j, hc, hterm⟩
    obtain ⟨i, hi⟩ := (coldAdjointEmbeddingMatching_next_none_iff m k e j).mp hterm
    exact ⟨i, Subtype.ext ((congrArg M.componentOf hi).trans hc)⟩

private theorem coldAdjointRightBath_initial (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (j : Fin m) :
    ∀ a, (coldAdjointEmbeddingMatching m k e).next a ≠
      some (coldMarkedEmbeddingCompletion m k e (Fin.castAdd k j)) :=
  (coldAdjointEmbeddingMatching_noIncoming_iff m k e _).mpr
    ((coldMarkedEmbeddingCompletion_bath_range_iff m k e _).mpr ⟨j, rfl⟩)

/-- The relabelled bath labels enumerate exactly the same components
by their initial vertices. -/
def coldAdjointRightBathComponents (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Fin m ≃ (coldAdjointEmbeddingMatching m k e).OpenComponents := by
  let M := coldAdjointEmbeddingMatching m k e
  let a (j : Fin m) := coldMarkedEmbeddingCompletion m k e (Fin.castAdd k j)
  have h0 (j : Fin m) : ∀ i, M.next i ≠ some (a j) := coldAdjointRightBath_initial m k e j
  let f (j : Fin m) : M.OpenComponents := ⟨M.componentOf (a j), by
    obtain ⟨last, hcomp, hlast⟩ := M.exists_terminal_of_initial (h0 j)
    exact ⟨last, hcomp.symm, hlast⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    apply Fin.castAdd_injective m k
    apply (coldMarkedEmbeddingCompletion m k e).injective
    exact M.distinct_component_of_distinct_initials (h0 i) (h0 j) (congrArg Subtype.val h)
  · intro c
    obtain ⟨x, hxc, hx⟩ := M.exists_initial_of_openComponent c
    have hxR := (coldAdjointEmbeddingMatching_noIncoming_iff m k e x).mp hx
    obtain ⟨j, hj⟩ := (coldMarkedEmbeddingCompletion_bath_range_iff m k e x).mp hxR
    exact ⟨j, Subtype.ext ((congrArg M.componentOf hj).trans hxc)⟩

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

def openComponentLast (c : M.OpenComponents) : M.ComponentVertices c.val :=
  ⟨Classical.choose c.property, (Classical.choose_spec c.property).1⟩

def openComponentFirst [Finite ι] (c : M.OpenComponents) : M.ComponentVertices c.val :=
  ⟨Classical.choose (M.exists_initial_of_openComponent c),
    (Classical.choose_spec (M.exists_initial_of_openComponent c)).1⟩

theorem openComponentLast_terminal (c : M.OpenComponents) : M.next (M.openComponentLast c).val = none :=
  (Classical.choose_spec c.property).2

theorem openComponentFirst_initial [Finite ι] (c : M.OpenComponents) :
    ∀ a, M.next a ≠ some (M.openComponentFirst c).val :=
  (Classical.choose_spec (M.exists_initial_of_openComponent c)).2

end PartialMatching

theorem coldAdjointLeftBathComponents_endpoint (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (j : Fin m) :
    ((coldAdjointEmbeddingMatching m k e).openComponentLast (coldAdjointLeftBathComponents m k e j)).val =
      Fin.castAdd k j := by
  let M := coldAdjointEmbeddingMatching m k e
  let c := coldAdjointLeftBathComponents m k e j
  exact M.distinct_component_of_distinct_terminals (M.openComponentLast_terminal c)
    (coldAdjointEmbeddingMatching_bath m k e j) (M.openComponentLast c).property

theorem coldAdjointRightBathComponents_endpoint (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (j : Fin m) :
    ((coldAdjointEmbeddingMatching m k e).openComponentFirst (coldAdjointRightBathComponents m k e j)).val =
      coldMarkedEmbeddingCompletion m k e (Fin.castAdd k j) := by
  let M := coldAdjointEmbeddingMatching m k e
  let c := coldAdjointRightBathComponents m k e j
  exact M.distinct_component_of_distinct_initials (M.openComponentFirst_initial c)
    (coldAdjointRightBath_initial m k e j) (M.openComponentFirst c).property

/-- The two physical bath test values are recovered from the terminal
and initial observations of the same open components. Both may use the
original bath label order because the bath test is bosonic. -/
theorem coldAdjointBathWaves_eq_openComponentObservations (b : Box) (m k : ℕ)
    (e : Fin k ↪ Fin (m + k))
    (F : Configuration (b.withParticles m) → ℂ)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y)
    (x : Configuration (b.withParticles (m + k))) :
    let M := coldAdjointEmbeddingMatching m k e
    let L := coldAdjointLeftBathComponents m k e
    F (splitConfiguration m k b.side x).1 = F (fun j ↦ x (M.openComponentLast (L j)).val) ∧
    F (splitConfiguration m k b.side (relabelConfiguration (b.withParticles (m + k))
      (coldMarkedEmbeddingCompletion m k e) x)).1 =
      F (fun j ↦ x (M.openComponentFirst (L j)).val) := by
  intro M L
  let R := coldAdjointRightBathComponents m k e
  constructor
  · congr 1
    funext j
    exact congrArg x (coldAdjointLeftBathComponents_endpoint m k e j).symm
  · let Y : Configuration (b.withParticles m) := fun j ↦ x (M.openComponentFirst (L j)).val
    let τ := R.trans L.symm
    have hY : (splitConfiguration m k b.side (relabelConfiguration (b.withParticles (m + k))
        (coldMarkedEmbeddingCompletion m k e) x)).1 = relabelConfiguration (b.withParticles m) τ Y := by
      funext j
      simp only [splitConfiguration, relabelConfiguration_apply, Y, τ, Equiv.trans_apply]
      rw [L.apply_symm_apply]
      exact congrArg x (coldAdjointRightBathComponents_endpoint m k e j).symm
    rw [hY, hSym]

end
end BoseEinstein.MarkedSegment

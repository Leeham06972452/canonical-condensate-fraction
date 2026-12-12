import BoseEinstein.WarmTransportBathSegmentDeletion

/-! # Bath permutation of an inclusive disjoint whole-period family -/

namespace BoseEinstein.MarkedSegment

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- An ordered family of whole-period windows with distinct cut labels,
including the right endpoint of every window. -/
abbrev WholePeriodOpenFamily (N m n : ℕ) :=
  {p : Equiv.Perm (Fin N) × (Fin n → Fin N) //
    Function.Injective (fun a : Fin n × Fin (m + 1) ↦ (p.1 ^ a.2.val) (p.2 a.1))}

namespace WholePeriodOpenFamily

variable {N m n : ℕ} (p : WholePeriodOpenFamily N m n)

abbrev closing := p.val.1
abbrev start := p.val.2

/-- The chronological removed labels, indexed by window and leg. -/
def leg : Fin n × Fin m ↪ Fin N where
  toFun a := (p.closing ^ a.2.val) (p.start a.1)
  inj' := by
    intro a b h
    have h' : (a.1, a.2.castSucc) = (b.1, b.2.castSucc) := p.property h
    exact Prod.ext (congrArg (fun z : Fin n × Fin (m + 1) ↦ z.1) h')
      (Fin.castSucc_injective m (congrArg (fun z : Fin n × Fin (m + 1) ↦ z.2) h'))

/-- The same labels on a single finite index for the canonical factorial. -/
def legs : Fin (n * m) ↪ Fin N :=
  finProdFinEquiv.symm.toEmbedding.trans p.leg

theorem range_legs : Set.range p.legs = Set.range p.leg := by
  ext x
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨finProdFinEquiv.symm j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨finProdFinEquiv j, by simpa [legs] using hj⟩

abbrev Bath := {x : Fin N // x ∉ Set.range p.legs}

theorem pow_succ_apply (i : Fin n) (j : ℕ) :
    (p.closing ^ (j + 1)) (p.start i) = p.closing ((p.closing ^ j) (p.start i)) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- Each terminal label belongs to the surviving bath. -/
def root (i : Fin n) : p.Bath := ⟨(p.closing ^ m) (p.start i), by
  rw [p.range_legs]
  rintro ⟨⟨a, j⟩, hj⟩
  have h : (a, j.castSucc) = (i, Fin.last m) := p.property hj
  exact (Fin.ne_of_lt (Fin.castSucc_lt_last j)) (congrArg Prod.snd h)⟩

theorem root_injective : Function.Injective p.root := by
  intro i j h
  have h' : (i, Fin.last m) = (j, Fin.last m) := p.property (congrArg Subtype.val h)
  exact congrArg Prod.fst h'

theorem start_injective : Function.Injective p.start := by
  intro i j h
  have h' : (i, (0 : Fin (m + 1))) = (j, 0) := p.property (by simpa using h)
  exact congrArg Prod.fst h'

theorem start_mem_legs (hm : 0 < m) (i : Fin n) : p.start i ∈ Set.range p.legs := by
  rw [p.range_legs]
  refine ⟨(i, ⟨0, hm⟩), ?_⟩
  change (p.closing ^ (0 : ℕ)) (p.start i) = p.start i
  simp

theorem closing_bath_ne_root (hm : 0 < m) (x : p.Bath) (i : Fin n) :
    p.closing x.val ≠ (p.root i).val := by
  intro h
  apply x.property
  simp only [p.range_legs]
  refine ⟨(i, ⟨m - 1, by omega⟩), p.closing.injective ?_⟩
  change p.closing ((p.closing ^ (m - 1)) (p.start i)) = p.closing x.val
  rw [← p.pow_succ_apply, show m - 1 + 1 = m by omega]
  exact h.symm

theorem closing_bath_mem_legs_iff (hm : 0 < m) (x : p.Bath) :
    p.closing x.val ∈ Set.range p.legs ↔ ∃ i, p.closing x.val = p.start i := by
  constructor
  · intro hMem
    obtain ⟨⟨i, j⟩, hj⟩ := (show p.closing x.val ∈ Set.range p.leg by
      simpa only [p.range_legs] using hMem)
    obtain h | h := Nat.eq_zero_or_pos j.val
    · change (p.closing ^ j.val) (p.start i) = p.closing x.val at hj
      exact ⟨i, by simpa [h] using hj.symm⟩
    · exfalso
      apply x.property
      simp only [p.range_legs]
      refine ⟨(i, ⟨j.val - 1, by have := j.isLt; omega⟩), p.closing.injective ?_⟩
      change p.closing ((p.closing ^ (j.val - 1)) (p.start i)) = p.closing x.val
      rwa [← p.pow_succ_apply, show j.val - 1 + 1 = j.val by omega]
  · rintro ⟨i, hi⟩
    rw [hi]
    exact p.start_mem_legs hm i

private def bathTarget (hm : 0 < m) (x : p.Bath) : p.Bath :=
  if h : ∃ i, p.closing x.val = p.start i then p.root h.choose
  else ⟨p.closing x.val, fun hx ↦ h ((p.closing_bath_mem_legs_iff hm x).mp hx)⟩

private theorem bathTarget_eq_root_of (hm : 0 < m) (x : p.Bath) (i : Fin n)
    (h : p.closing x.val = p.start i) : p.bathTarget hm x = p.root i := by
  have he : ∃ j, p.closing x.val = p.start j := ⟨i, h⟩
  rw [bathTarget, dite_eq_left he, p.start_injective (he.choose_spec.symm.trans h)]

private theorem bathTarget_val_of (hm : 0 < m) (x : p.Bath)
    (h : ¬∃ i, p.closing x.val = p.start i) : (p.bathTarget hm x).val = p.closing x.val := by
  rw [bathTarget, dite_eq_right h]

private theorem bathTarget_injective (hm : 0 < m) : Function.Injective (p.bathTarget hm) := by
  intro x y hxy
  apply Subtype.ext
  apply p.closing.injective
  by_cases hx : ∃ i, p.closing x.val = p.start i
  · obtain ⟨i, hi⟩ := hx
    rw [p.bathTarget_eq_root_of hm x i hi] at hxy
    by_cases hy : ∃ j, p.closing y.val = p.start j
    · obtain ⟨j, hj⟩ := hy
      rw [p.bathTarget_eq_root_of hm y j hj] at hxy
      exact hi.trans ((congrArg p.start (p.root_injective hxy)).trans hj.symm)
    · exact (p.closing_bath_ne_root hm y i ((p.bathTarget_val_of hm y hy).symm.trans
        (congrArg Subtype.val hxy).symm)).elim
  · by_cases hy : ∃ j, p.closing y.val = p.start j
    · obtain ⟨j, hj⟩ := hy
      rw [p.bathTarget_eq_root_of hm y j hj] at hxy
      exact (p.closing_bath_ne_root hm x j ((p.bathTarget_val_of hm x hx).symm.trans
        (congrArg Subtype.val hxy))).elim
    · exact (p.bathTarget_val_of hm x hx).symm.trans
        ((congrArg Subtype.val hxy).trans (p.bathTarget_val_of hm y hy))

/-- The surviving closing permutation contracts each removed window. -/
def bathPerm (hm : 0 < m) : Equiv.Perm p.Bath :=
  Equiv.ofBijective (p.bathTarget hm)
    ⟨p.bathTarget_injective hm, Finite.surjective_of_injective (p.bathTarget_injective hm)⟩

theorem bathPerm_eq_root_iff (hm : 0 < m) (x : p.Bath) (i : Fin n) :
    p.bathPerm hm x = p.root i ↔ p.closing x.val = p.start i := by
  refine ⟨?_, p.bathTarget_eq_root_of hm x i⟩
  intro h
  by_cases he : ∃ j, p.closing x.val = p.start j
  · obtain ⟨j, hj⟩ := he
    have hroot : p.root j = p.root i := (p.bathTarget_eq_root_of hm x j hj).symm.trans h
    exact hj.trans (congrArg p.start (p.root_injective hroot))
  · exact (p.closing_bath_ne_root hm x i ((p.bathTarget_val_of hm x he).symm.trans
      (congrArg Subtype.val h))).elim

theorem closing_bath_apply_of_not_root (hm : 0 < m) (x : p.Bath)
    (hx : ¬∃ i, p.bathPerm hm x = p.root i) :
    p.closing x.val = (p.bathPerm hm x).val :=
  (p.bathTarget_val_of hm x (fun ⟨i, hi⟩ ↦ hx ⟨i, (p.bathPerm_eq_root_iff hm x i).mpr hi⟩)).symm

end WholePeriodOpenFamily
end
end BoseEinstein.MarkedSegment

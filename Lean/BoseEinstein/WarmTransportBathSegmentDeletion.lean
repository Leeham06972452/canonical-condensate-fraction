import BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini
import Mathlib.Data.Fintype.CardEmbedding

/-! Closing-permutation coordinates after removing one proper whole-period segment. -/

namespace BoseEinstein.MarkedSegment

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- A starting cut whose `m` outgoing legs leave at least one more leg
in the same cycle. -/
abbrev WholePeriodOpenSegment (N m : ℕ) := {p : Equiv.Perm (Fin N) × Fin N //
  Function.Injective (fun j : Fin (m + 1) ↦ (p.1 ^ j.val) p.2)}

namespace WholePeriodOpenSegment

variable {N m : ℕ} (p : WholePeriodOpenSegment N m)

abbrev closing := p.val.1
abbrev start := p.val.2

/-- The chronological labels of the outgoing legs being deleted. -/
def legs : Fin m ↪ Fin N :=
  ⟨fun j ↦ (p.closing ^ j.val) p.start, p.property.comp (Fin.castSucc_injective m)⟩

abbrev Bath := {i : Fin N // i ∉ Set.range p.legs}

private theorem pow_succ_apply (j : ℕ) :
    (p.closing ^ (j + 1)) p.start = p.closing ((p.closing ^ j) p.start) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- The terminal cut is a surviving label because the segment is proper. -/
def root : p.Bath := ⟨(p.closing ^ m) p.start, by
  rintro ⟨j, hj⟩
  have h : j.castSucc = Fin.last m := p.property hj
  exact (Fin.ne_of_lt (Fin.castSucc_lt_last j)) h⟩

theorem start_mem_legs (hm : 0 < m) : p.start ∈ Set.range p.legs :=
  ⟨⟨0, hm⟩, by simp [legs]⟩

theorem closing_bath_ne_root (hm : 0 < m) (i : p.Bath) : p.closing i.val ≠ p.root.val := by
  intro h
  apply i.property
  refine ⟨⟨m - 1, by omega⟩, p.closing.injective ?_⟩
  change p.closing ((p.closing ^ (m - 1)) p.start) = p.closing i.val
  rw [← p.pow_succ_apply, show m - 1 + 1 = m by omega]
  exact h.symm

theorem closing_bath_mem_legs_iff (hm : 0 < m) (i : p.Bath) :
    p.closing i.val ∈ Set.range p.legs ↔ p.closing i.val = p.start := by
  constructor
  · rintro ⟨j, hj⟩
    obtain h | h := Nat.eq_zero_or_pos j.val
    · simpa only [legs, Function.Embedding.coeFn_mk, h, pow_zero, Equiv.Perm.one_apply] using hj.symm
    · exfalso
      apply i.property
      refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, p.closing.injective ?_⟩
      change p.closing ((p.closing ^ (j.val - 1)) p.start) = p.closing i.val
      rwa [← p.pow_succ_apply, show j.val - 1 + 1 = j.val by omega]
  · rintro h
    rw [h]
    exact p.start_mem_legs hm

private def bathTarget (hm : 0 < m) (i : p.Bath) : p.Bath :=
  if h : p.closing i.val = p.start then p.root else
    ⟨p.closing i.val, fun he ↦ h ((p.closing_bath_mem_legs_iff hm i).mp he)⟩

private theorem injective_bathTarget (hm : 0 < m) : Function.Injective (p.bathTarget hm) := by
  intro i j h
  have hVal := congrArg Subtype.val h
  apply Subtype.ext
  apply p.closing.injective
  by_cases hi : p.closing i.val = p.start <;> by_cases hj : p.closing j.val = p.start
  · exact hi.trans hj.symm
  · exact (p.closing_bath_ne_root hm j (by simpa [bathTarget, hi, hj] using hVal.symm)).elim
  · exact (p.closing_bath_ne_root hm i (by simpa [bathTarget, hi, hj] using hVal)).elim
  · simpa [bathTarget, hi, hj] using hVal

/-- The bath inherits the closing permutation with the deleted string
contracted to its terminal label. -/
def bathPerm (hm : 0 < m) : Equiv.Perm p.Bath :=
  Equiv.ofBijective (p.bathTarget hm) ⟨p.injective_bathTarget hm,
    Finite.surjective_of_injective (p.injective_bathTarget hm)⟩

theorem closing_bath_apply (hm : 0 < m) (i : p.Bath) :
    p.closing i.val = if p.bathPerm hm i = p.root then p.start else (p.bathPerm hm i).val := by
  change p.closing i.val = if p.bathTarget hm i = p.root then p.start else (p.bathTarget hm i).val
  by_cases hi : p.closing i.val = p.start
  · simp [bathTarget, hi]
  · have hval : (p.bathTarget hm i).val = p.closing i.val := by simp [bathTarget, hi]
    have hne : p.bathTarget hm i ≠ p.root := fun he ↦ p.closing_bath_ne_root hm i
      (hval.symm.trans (congrArg Subtype.val he))
    rw [ite_eq_right hne, hval]

/-- Number the surviving labels using only the ordered deleted labels. -/
def bathChart (e : Fin m ↪ Fin N) : {i : Fin N // i ∉ Set.range e} ≃ Fin (N - m) := by
  have h := Fintype.card_congr (Equiv.Set.sumCompl (Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_congr (Equiv.ofInjective e e.injective).symm,
    Fintype.card_fin] at h
  change m + Fintype.card {i : Fin N // i ∉ Set.range e} = N at h
  exact Fintype.equivFinOfCardEq (by omega)

/-- Record the ordered deleted legs, the bath root, and the contracted
closing permutation on the remaining labels. -/
def encoding (hm : 0 < m) : (Fin m ↪ Fin N) ×
    (Fin (N - m) × Equiv.Perm (Fin (N - m))) :=
  (p.legs, bathChart p.legs p.root, (bathChart p.legs).permCongr (p.bathPerm hm))

theorem encoding_injective (hm : 0 < m) :
    Function.Injective (fun p : WholePeriodOpenSegment N m ↦ p.encoding hm) := by
  intro p q h
  have hLegs : p.legs = q.legs := congrArg Prod.fst h
  have hLeg (j : Fin m) : p.legs j = q.legs j := congrArg (fun e : Fin m ↪ Fin N ↦ e j) hLegs
  have hStart : p.start = q.start := by simpa [legs] using hLeg ⟨0, hm⟩
  have hRoot : p.root.val = q.root.val := by
    have h' := congrArg (fun z : (Fin m ↪ Fin N) × (Fin (N - m) × Equiv.Perm (Fin (N - m))) ↦ z.2.1) h
    change bathChart p.legs p.root = bathChart q.legs q.root at h'
    let hAux (e : Fin m ↪ Fin N) (j : Fin (N - m)) := ((bathChart e).symm j).val
    calc
      _ = hAux p.legs (bathChart p.legs p.root) := by simp [hAux]
      _ = hAux q.legs (bathChart q.legs q.root) := congrArg₂ hAux hLegs h'
      _ = _ := by simp [hAux]
  have hPerm : (bathChart p.legs).permCongr (p.bathPerm hm) =
      (bathChart q.legs).permCongr (q.bathPerm hm) := congrArg (fun z ↦ z.2.2) h
  have hClosing : p.closing = q.closing := by
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Set.range p.legs
    · obtain ⟨j, rfl⟩ := hi
      rw [show p.closing (p.legs j) = (p.closing ^ (j.val + 1)) p.start from (p.pow_succ_apply j.val).symm,
        hLeg j,
        show q.closing (q.legs j) = (q.closing ^ (j.val + 1)) q.start from (q.pow_succ_apply j.val).symm]
      by_cases hj : j.val + 1 < m
      · exact hLeg ⟨j.val + 1, hj⟩
      · have : j.val + 1 = m := by have := j.isLt; omega
        rw [this]
        exact hRoot
    · have hiq : i ∉ Set.range q.legs := hLegs ▸ hi
      let i₁ : p.Bath := ⟨i, hi⟩
      let i₂ : q.Bath := ⟨i, hiq⟩
      have hChart (e f : Fin m ↪ Fin N) (he : e = f) (j : Fin N) (hj : j ∉ Set.range e) :
          bathChart e ⟨j, hj⟩ = bathChart f ⟨j, he ▸ hj⟩ := by subst f; rfl
      have hSame : bathChart p.legs i₁ = bathChart q.legs i₂ := hChart p.legs q.legs hLegs i hi
      have hValue : (p.bathPerm hm i₁).val = (q.bathPerm hm i₂).val := by
        let A (e : Fin m ↪ Fin N) (j : Fin (N - m)) := ((bathChart e).symm j).val
        let j₁ := bathChart p.legs i₁
        let j₂ := bathChart q.legs i₂
        let e₁ := (bathChart p.legs).permCongr (p.bathPerm hm)
        let e₂ := (bathChart q.legs).permCongr (q.bathPerm hm)
        calc
          _ = A p.legs (e₁ j₁) := by simp [A, j₁, e₁]
          _ = A q.legs (e₂ j₂) := congrArg₂ A hLegs (congrArg₂ (fun e j ↦ e j) hPerm hSame)
          _ = _ := by simp [A, j₂, e₂]
      have hAtRoot : p.bathPerm hm i₁ = p.root ↔ q.bathPerm hm i₂ = q.root := by
        simp only [Subtype.ext_iff, hValue, hRoot]
      change p.closing i₁.val = q.closing i₂.val
      rw [p.closing_bath_apply hm, q.closing_bath_apply hm]
      exact if_congr hAtRoot hStart hValue
  exact Subtype.ext (Prod.ext hClosing hStart)

/-- A nonnegative one-segment weight sums with the descending factorial
of the removed ordered labels, leaving precisely one tagged bath root. -/
theorem sum_le_bath (hm : 0 < m)
    (f : WholePeriodOpenSegment N m → ℝ≥0∞)
    (g : Fin (N - m) → Equiv.Perm (Fin (N - m)) → ℝ≥0∞)
    (h : ∀ p, f p ≤ g (p.encoding hm).2.1 (p.encoding hm).2.2) :
    (∑ p, f p) ≤ (N.descFactorial m : ℝ≥0∞) * ∑ j, ∑ σ, g j σ := by
  let E := (Fin m ↪ Fin N) × (Fin (N - m) × Equiv.Perm (Fin (N - m)))
  calc
    _ ≤ ∑ e : E, g e.2.1 e.2.2 :=
      Finset.sum_le_sum_of_injOn (fun p ↦ p.encoding hm) (encoding_injective hm).injOn
        (Finset.subset_univ _) (fun p _ ↦ h p) (fun _ _ _ ↦ bot_le)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_embedding_eq, Fintype.card_fin]

end WholePeriodOpenSegment
end
end BoseEinstein.MarkedSegment

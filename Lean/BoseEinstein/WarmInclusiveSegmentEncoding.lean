import BoseEinstein.WarmInclusiveSegmentBath

/-! # Ordered removal and the canonical descending factorial -/

namespace BoseEinstein.MarkedSegment.WholePeriodOpenFamily

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

variable {N m n : ℕ} (p : WholePeriodOpenFamily N m n)

/-- Distinct canonical bath coordinates at the marked terminal cuts. -/
def rawRoot : Fin n ↪ Fin (N - n * m) :=
  (⟨p.root, p.root_injective⟩ : Fin n ↪ p.Bath).trans
    (WholePeriodOpenSegment.bathChart p.legs).toEmbedding

/-- The compressed bath permutation on the canonical bath sector. -/
def rawPerm (hm : 0 < m) : Equiv.Perm (Fin (N - n * m)) :=
  (WholePeriodOpenSegment.bathChart p.legs).permCongr (p.bathPerm hm)

/-- Store the removed labels, surviving terminal labels, and compressed
permutation. Each family is determined by these data. -/
def encoding (hm : 0 < m) : (Fin (n * m) ↪ Fin N) ×
    ((Fin n ↪ Fin (N - n * m)) × Equiv.Perm (Fin (N - n * m))) :=
  (p.legs, p.rawRoot, p.rawPerm hm)

theorem legs_apply_pair (i : Fin n) (j : Fin m) :
    p.legs (finProdFinEquiv (i, j)) = (p.closing ^ j.val) (p.start i) := by
  simp only [legs, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rfl

private theorem bathChart_congr {e f : Fin (n * m) ↪ Fin N} (he : e = f)
    (x : Fin N) (hx : x ∉ Set.range e) :
    WholePeriodOpenSegment.bathChart e ⟨x, hx⟩ =
      WholePeriodOpenSegment.bathChart f ⟨x, he ▸ hx⟩ := by
  subst f
  rfl

set_option maxHeartbeats 1600000 in
theorem encoding_injective (hm : 0 < m) :
    Function.Injective (fun p : WholePeriodOpenFamily N m n ↦ p.encoding hm) := by
  intro p q h
  have hLegs : p.legs = q.legs := congrArg Prod.fst h
  have hRoot : p.rawRoot = q.rawRoot := congrArg (fun x ↦ x.2.1) h
  have hPerm : p.rawPerm hm = q.rawPerm hm := congrArg (fun x ↦ x.2.2) h
  have hLeg (i : Fin n) (j : Fin m) :
      (p.closing ^ j.val) (p.start i) = (q.closing ^ j.val) (q.start i) := by
    rw [← p.legs_apply_pair i j, ← q.legs_apply_pair i j, hLegs]
  have hStart (i : Fin n) : p.start i = q.start i := by simpa using hLeg i ⟨0, hm⟩
  let label (e : Fin (n * m) ↪ Fin N) (j : Fin (N - n * m)) :=
    ((WholePeriodOpenSegment.bathChart e).symm j).val
  have hRootVal (i : Fin n) : (p.root i).val = (q.root i).val := by
    have hp : label p.legs (p.rawRoot i) = (p.root i).val := by simp [label, rawRoot]
    have hq : label q.legs (q.rawRoot i) = (q.root i).val := by simp [label, rawRoot]
    rw [← hp, ← hq, hLegs, hRoot]
  apply Subtype.ext
  refine Prod.ext (Equiv.ext fun x ↦ ?_) (funext hStart)
  change p.closing x = q.closing x
  by_cases hx : x ∈ Set.range p.legs
  · obtain ⟨⟨i, j⟩, hj⟩ := (show x ∈ Set.range p.leg by simpa only [p.range_legs] using hx)
    change (p.closing ^ j.val) (p.start i) = x at hj
    rw [← hj]
    conv_rhs => rw [hLeg i j]
    rw [← p.pow_succ_apply, ← q.pow_succ_apply]
    by_cases hStep : j.val + 1 < m
    · exact hLeg i ⟨j.val + 1, hStep⟩
    · have hLast : j.val + 1 = m := by have := j.isLt; omega
      rw [hLast]
      exact hRootVal i
  · let xp : p.Bath := ⟨x, hx⟩
    let xq : q.Bath := ⟨x, hLegs ▸ hx⟩
    let j₁ := WholePeriodOpenSegment.bathChart p.legs xp
    let j₂ := WholePeriodOpenSegment.bathChart q.legs xq
    have hIndex : j₁ = j₂ := bathChart_congr hLegs x hx
    have hTarget : (p.bathPerm hm xp).val = (q.bathPerm hm xq).val := by
      have h₁ : label p.legs (p.rawPerm hm j₁) = (p.bathPerm hm xp).val := by
        simp [label, rawPerm, j₁]
      have h₂ : label q.legs (q.rawPerm hm j₂) = (q.bathPerm hm xq).val := by
        simp [label, rawPerm, j₂]
      rw [← h₁, ← h₂, hLegs, hPerm, hIndex]
    have hAtRoot (i : Fin n) : p.bathPerm hm xp = p.root i ↔ q.bathPerm hm xq = q.root i := by
      simp only [Subtype.ext_iff, hTarget, hRootVal]
    by_cases hAt : ∃ i, p.bathPerm hm xp = p.root i
    · obtain ⟨i, hi⟩ := hAt
      have hp := (p.bathPerm_eq_root_iff hm xp i).mp hi
      have hq := (q.bathPerm_eq_root_iff hm xq i).mp ((hAtRoot i).mp hi)
      exact hp.trans ((hStart i).trans hq.symm)
    · have hq : ¬∃ i, q.bathPerm hm xq = q.root i :=
        fun ⟨i, hi⟩ ↦ hAt ⟨i, (hAtRoot i).mpr hi⟩
      exact (p.closing_bath_apply_of_not_root hm xp hAt).trans
        (hTarget.trans (q.closing_bath_apply_of_not_root hm xq hq).symm)

/-- The ordered removed label assignments cost one descending factorial,
leaving only the distinct roots and the compressed bath permutation. -/
theorem sum_le_bath (hm : 0 < m) (f : WholePeriodOpenFamily N m n → ℝ≥0∞)
    (g : (Fin n ↪ Fin (N - n * m)) → Equiv.Perm (Fin (N - n * m)) → ℝ≥0∞)
    (h : ∀ p, f p ≤ g p.rawRoot (p.rawPerm hm)) :
    (∑ p, f p) ≤ (N.descFactorial (n * m) : ℝ≥0∞) * ∑ e, ∑ σ, g e σ := by
  let E := (Fin (n * m) ↪ Fin N) ×
    ((Fin n ↪ Fin (N - n * m)) × Equiv.Perm (Fin (N - n * m)))
  calc
    _ ≤ ∑ e : E, g e.2.1 e.2.2 :=
      Finset.sum_le_sum_of_injOn (fun p ↦ p.encoding hm) (encoding_injective hm).injOn
        (Finset.subset_univ _) (fun p _ ↦ h p) (fun _ _ _ ↦ bot_le)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_embedding_eq, Fintype.card_fin]

end
end BoseEinstein.MarkedSegment.WholePeriodOpenFamily

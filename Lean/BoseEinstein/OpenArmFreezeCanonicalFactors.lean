import BoseEinstein.OpenArmFreezeCanonicalAggregation

/-! # Canonical bath, self and mutual factors of the sampled branch -/

namespace BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {I B Ω : Type*} [MeasurableSpace Ω] {F : Finset I}
  {P : Fin b.particles → Type*} [∀ i, Fintype (P i)]


variable {pieces : PhysicalPieces F (ConfigurationPath 1 b.side) Ω P} {z : Ω × (FrozenArm F → (ConfigurationPath 1 b.side))}
  (D : WholePathReadout pieces z B)

private def frozenMember (e : OpenArmCutComparison P) : Option B :=
  match D.firstTag e, D.secondTag e with
  | .inl _, .inr i | .inr i, .inl _ => some i
  | _, _ => none

private def individualComparisons (v : (RemainingArm F)) : Finset (OpenArmCutComparison P) :=
  Finset.univ.filter fun e ↦ pieces.comparisonOwner e = .inr (.inl v)

omit [∀ i, Fintype (P i)] in
private theorem comparisonOwner_eq (e : OpenArmCutComparison P) :
    pieces.comparisonOwner e = openArmCutComparisonOwner ((D.firstTag e).elim some (fun _ ↦ none))
      ((D.secondTag e).elim some (fun _ ↦ none)) := by
  simp only [PhysicalPieces.comparisonOwner, firstTag, secondTag, D.owner_eq]

private theorem individualComparisons_filter_none_eq (v : (RemainingArm F)) :
    (individualComparisons (pieces := pieces) v).filter (fun e ↦ D.frozenMember e = none) =
      D.pairComparisons (.inl v) (.inl v) := by
  ext e
  simp only [individualComparisons, pairComparisons, Finset.mem_filter, Finset.mem_univ, true_and,
    D.comparisonOwner_eq, Sym2.eq_iff]
  cases h₁ : D.firstTag e with
  | inl a =>
    cases h₂ : D.secondTag e with
    | inl c =>
      by_cases h : a = c
      · subst c
        simp [h₁, h₂, frozenMember, openArmCutComparisonOwner]
      · simp [h₁, h₂, frozenMember, openArmCutComparisonOwner, h]
        exact fun ha hc ↦ h (ha.trans hc.symm)
    | inr j => simp [h₁, h₂, frozenMember, openArmCutComparisonOwner]
  | inr i => cases h₂ : D.secondTag e <;> simp [h₁, h₂, frozenMember, openArmCutComparisonOwner]

private theorem individualComparisons_filter_some_eq (v : (RemainingArm F)) (i : B) :
    (individualComparisons (pieces := pieces) v).filter (fun e ↦ D.frozenMember e = some i) =
      D.pairComparisons (.inl v) (.inr i) := by
  ext e
  simp only [individualComparisons, pairComparisons, Finset.mem_filter, Finset.mem_univ, true_and,
    D.comparisonOwner_eq, Sym2.eq_iff]
  cases h₁ : D.firstTag e with
  | inl a =>
    cases h₂ : D.secondTag e with
    | inl c => simp [h₁, h₂, frozenMember]
    | inr j => simp [h₁, h₂, frozenMember, openArmCutComparisonOwner]
  | inr j =>
    cases h₂ : D.secondTag e <;> simp [h₁, h₂, frozenMember, openArmCutComparisonOwner, and_comm]

private theorem mutualComparisons_eq (v w : (RemainingArm F)) (hvw : v ≠ w) :
    Finset.univ.filter (fun e ↦ pieces.comparisonOwner e = .inr (.inr s(v, w))) =
      D.pairComparisons (.inl v) (.inl w) := by
  ext e
  simp only [pairComparisons, Finset.mem_filter, Finset.mem_univ, true_and, D.comparisonOwner_eq, Sym2.eq_iff]
  cases h₁ : D.firstTag e with
  | inl a =>
    cases h₂ : D.secondTag e with
    | inl c =>
      by_cases h : a = c
      · subst c
        simp only [Sum.elim_inl, openArmCutComparisonOwner, ↓reduceIte, Sum.inr.injEq,
          reduceCtorEq, Sum.inl.injEq, false_iff]
        rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact hvw (h₁.symm.trans h₂)
        · exact hvw (h₂.symm.trans h₁)
      · simp [openArmCutComparisonOwner, h]
    | inr j => simp [openArmCutComparisonOwner]
  | inr i => cases h₂ : D.secondTag e <;> simp [openArmCutComparisonOwner]

include D in
omit [∀ i, Fintype (P i)] in
private theorem no_mutual_diagonal (v : (RemainingArm F)) (e : OpenArmCutComparison P) :
    pieces.comparisonOwner e ≠ .inr (.inr s(v, v)) := by
  rw [D.comparisonOwner_eq]
  cases h₁ : D.firstTag e with
  | inl a =>
    cases h₂ : D.secondTag e with
    | inl c =>
      by_cases h : a = c
      · simp [openArmCutComparisonOwner, h]
      · simp [openArmCutComparisonOwner, h]
        exact fun ha hc ↦ h (ha.trans hc.symm)
    | inr j => simp [openArmCutComparisonOwner]
  | inr i => cases h₂ : D.secondTag e <;> simp [openArmCutComparisonOwner]

variable (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (interaction : Interaction) (t : ℝ)

set_option maxHeartbeats 1200000 in
/-- The sampled branch's one-arm product is exactly its canonical frozen
bath product and its canonical self-interaction. No original elementary
comparison is duplicated in the self factor. -/
theorem factor_individual_eq [Fintype B] (v : (RemainingArm F)) (y : (RemainingArm F) → (ConfigurationPath 1 b.side)) :
    let S := D.comparisonTimes cut t (.inl v) (.inl v)
    let T (i : B) := D.comparisonTimes cut t (.inl v) (.inr i)
    pieces.factor cut interaction t (.inr (.inl v)) z y =
      (∏ i, ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction (T i).overlap (T i).phase (y v, D.frozen i))) *
        ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction S.overlap S.phase (y v, y v)) := by
  intro S T
  have hFiber (a : Option B) :
      (individualComparisons (pieces := pieces) v).filter (fun e ↦ D.frozenMember e = a) =
        D.pairComparisons (.inl v) (a.elim (.inl v) Sum.inr) := by
    cases a
    · exact D.individualComparisons_filter_none_eq v
    · exact D.individualComparisons_filter_some_eq v _
  unfold factor
  rw [← Finset.prod_filter]
  change (∏ e ∈ individualComparisons (pieces := pieces) v, pieces.comparison cut interaction t e z y) = _
  rw [← Finset.prod_fiberwise _ D.frozenMember, Fintype.prod_option, mul_comm]
  have hSelf := D.ofReal_pairWeight_eq_prod_comparisons cut t interaction (.inl v) (.inl v) y
  have hBath (i : B) := D.ofReal_pairWeight_eq_prod_comparisons cut t interaction (.inl v) (.inr i) y
  simp only [hFiber]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ (hBath i).symm) hSelf.symm

/-- The sampled branch's pair product is the canonical weight on the two
distinct whole arms in either chosen orientation. -/
theorem factor_mutual_eq (v w : (RemainingArm F)) (hvw : v ≠ w) (y : (RemainingArm F) → (ConfigurationPath 1 b.side)) :
    let T := D.comparisonTimes cut t (.inl v) (.inl w)
    pieces.factor cut interaction t (.inr (.inr s(v, w))) z y =
      ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction T.overlap T.phase (y v, y w)) := by
  intro T
  unfold factor
  rw [← Finset.prod_filter, D.mutualComparisons_eq v w hvw]
  exact (D.ofReal_pairWeight_eq_prod_comparisons cut t interaction (.inl v) (.inl w) y).symm

include D in
theorem factor_mutual_eq_one_of_isDiag (e : Sym2 (RemainingArm F)) (he : e.IsDiag) (y : (RemainingArm F) → (ConfigurationPath 1 b.side)) :
    pieces.factor cut interaction t (.inr (.inr e)) z y = 1 := by
  obtain ⟨⟨v, w⟩, rfl⟩ := Sym2.mk_surjective e
  change s(v, w).IsDiag at he
  obtain rfl := Sym2.mk_isDiag_iff.mp he
  unfold factor
  exact Finset.prod_eq_one fun e _ ↦ ite_eq_right (D.no_mutual_diagonal v e)

end
end BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout

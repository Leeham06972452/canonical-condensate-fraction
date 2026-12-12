import BoseEinstein.OpenArmIterativeFreeze
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Measurable freezing records and reconstruction from revealed data -/

namespace BoseEinstein.OpenArmFreezeRules

open MeasureTheory Set

noncomputable section

variable {I D : Type*} [DecidableEq I] (R : OpenArmFreezeRules I D)

/-- Running the freezing procedure on a smaller list gives the same rounds
when every omitted eligible record passes its tests against that whole list. -/
theorem frozenAt_eq_of_survivorsPass {S F : Finset I} (hFS : F ⊆ S) {d : I → D}
    (hPass : R.SurvivorsPass S F d) (n : ℕ) : R.frozenAt S d n = R.frozenAt F d n := by
  induction n with
  | zero =>
    change R.initial S d = R.initial F d
    ext i
    rw [R.mem_initial, R.mem_initial]
    constructor
    · rintro ⟨hi, hBad⟩
      have hNot (hiF : i ∉ F) : False := by
        rcases hBad with hb | ⟨j, hj, hji, h⟩
        · exact (hPass i hi hiF).1 hb
        · exact (hPass i hi hiF).2.1 j hj hji h
      refine ⟨not_not.mp hNot, ?_⟩
      rcases hBad with hb | ⟨j, hj, hji, h⟩
      · exact Or.inl hb
      · refine Or.inr ⟨j, ?_, hji, h⟩
        by_contra hjF
        exact (hPass j hj hjF).2.1 i hi hji.symm (R.close_symm h)
    · rintro ⟨hi, hb | ⟨j, hj, hji, h⟩⟩
      · exact ⟨hFS hi, Or.inl hb⟩
      · exact ⟨hFS hi, Or.inr ⟨j, hFS hj, hji, h⟩⟩
  | succ n ih =>
    change R.step S d (R.frozenAt S d n) = R.step F d (R.frozenAt F d n)
    rw [ih]
    ext i
    rw [R.mem_step, R.mem_step]
    constructor
    · rintro (hi | ⟨hi, hb⟩)
      · exact Or.inl hi
      · refine Or.inr ⟨?_, hb⟩
        by_contra hiF
        exact (hPass i hi hiF).2.2 (R.laterBad_mono (R.frozenAt_subset F d n) hb)
    · rintro (hi | ⟨hi, hb⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨hFS hi, hb⟩

/-- A terminal frozen set can be certified by rerunning the procedure on
the frozen records and checking the survivors against those records. -/
theorem final_eq_iff_final_on_frozen {S F : Finset I} (hFS : F ⊆ S) (d : I → D) :
    R.final S d = F ↔ R.final F d = F ∧ R.SurvivorsPass S F d := by
  have hFinal (hPass : R.SurvivorsPass S F d) : R.final S d = R.final F d :=
    (R.frozenAt_eq_of_survivorsPass hFS hPass S.card).trans
      (R.frozenAt_eq_final F d (Finset.card_le_card hFS))
  constructor
  · intro h
    have hPass := h ▸ R.survivorsPass_final S d
    exact ⟨(hFinal hPass).symm.trans h, hPass⟩
  · exact fun ⟨h, hPass⟩ ↦ (hFinal hPass).trans h

/-- The rounds on a finite list use only records at labels in that list. -/
theorem frozenAt_congr_records {S : Finset I} {d e : I → D} (h : ∀ i ∈ S, d i = e i)
    (n : ℕ) : R.frozenAt S d n = R.frozenAt S e n := by
  induction n with
  | zero =>
    change R.initial S d = R.initial S e
    ext i
    simp only [R.mem_initial]
    by_cases hi : i ∈ S
    · simp only [hi, true_and, h i hi]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, hj, hji, hb⟩
        exact ⟨j, hj, hji, h j hj ▸ hb⟩
      · rintro ⟨j, hj, hji, hb⟩
        exact ⟨j, hj, hji, (h j hj).symm ▸ hb⟩
    · simp only [hi, false_and]
  | succ n ih =>
    change R.step S d (R.frozenAt S d n) = R.step S e (R.frozenAt S e n)
    rw [ih]
    ext i
    simp only [R.mem_step]
    by_cases hi : i ∈ S
    · have hn (j : I) (hj : j ∈ R.frozenAt S e n) : d j = e j := h j (R.frozenAt_subset S e n hj)
      rw [h i hi, R.laterBad_congr hn]
    · simp only [hi, false_and]

section Measurable

variable [MeasurableSpace D]

/-- Measurability of the individual, pair, and later conflict tests. -/
structure MeasurableTests where
  initial : ∀ i, MeasurableSet {d : D | R.initialBad i d}
  close : ∀ i j, MeasurableSet {z : D × D | R.close i z.1 j z.2}
  later : ∀ F i, MeasurableSet {z : (I → D) × D | R.laterBad z.1 F i z.2}

variable [Fintype I]

private theorem measurableSet_finset_eq {Y : Type*} [MeasurableSpace Y] (g : Y → Finset I)
    (hm : ∀ i, MeasurableSet {y | i ∈ g y}) (F : Finset I) : MeasurableSet {y | g y = F} := by
  let E (i : I) : Set Y := if i ∈ F then {y | i ∈ g y} else {y | i ∈ g y}ᶜ
  have hE (i : I) : MeasurableSet (E i) := by
    by_cases hi : i ∈ F <;> simp [E, hi, hm i, (hm i).compl]
  have h : {y | g y = F} = ⋂ i, E i := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, E]
    constructor
    · intro he i
      by_cases hi : i ∈ F <;> simp [hi, he]
    · intro he
      ext i
      specialize he i
      by_cases hi : i ∈ F <;> simpa [hi] using he
  rw [h]
  exact MeasurableSet.iInter hE

omit [MeasurableSpace D] in
/-- The freezing tests viewed as events on an underlying sample space.
Both the test layout and the observed records can depend on the sample. -/
structure ObservedTests {Y : Type*} [MeasurableSpace Y] (rules : Y → OpenArmFreezeRules I D)
    (records : Y → I → D) where
  initial : ∀ i, MeasurableSet {y | (rules y).initialBad i (records y i)}
  close : ∀ i j, MeasurableSet {y | (rules y).close i (records y i) j (records y j)}
  later : ∀ F i, MeasurableSet {y | (rules y).laterBad (records y) F i (records y i)}

omit [Fintype I] [DecidableEq I] in
theorem MeasurableTests.observed (h : R.MeasurableTests) :
    ObservedTests (fun _ : I → D ↦ R) id where
  initial i := (measurable_pi_apply i) (h.initial i)
  close i j := by
    change MeasurableSet ((fun d : I → D ↦ (d i, d j)) ⁻¹' {z : D × D | R.close i z.1 j z.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (h.close i j)
  later F i := ((measurable_id.prodMk (measurable_pi_apply i)) (h.later F i))

omit [MeasurableSpace D] in
theorem ObservedTests.measurableSet_mem_initial {Y : Type*} [MeasurableSpace Y]
    {rules : Y → OpenArmFreezeRules I D} {records : Y → I → D}
    (h : ObservedTests rules records) (S : Finset I) (i : I) :
    MeasurableSet {y | i ∈ (rules y).initial S (records y)} := by
  let A (j : I) : Set Y := {y | j ∈ S ∧ j ≠ i ∧ (rules y).close i (records y i) j (records y j)}
  have hA (j : I) : MeasurableSet (A j) := by
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (h.close i j))
  have hSet : {y | i ∈ (rules y).initial S (records y)} = {y | i ∈ S} ∩
      ({y | (rules y).initialBad i (records y i)} ∪ ⋃ j, A j) := by
    ext y
    simp only [mem_ofPred_eq, mem_initial, mem_inter_iff, mem_union, mem_iUnion, A]
  rw [hSet]
  exact (MeasurableSet.const _).inter ((h.initial i).union (MeasurableSet.iUnion hA))

omit [MeasurableSpace D] [Fintype I] in
theorem ObservedTests.measurableSet_mem_step {Y : Type*} [MeasurableSpace Y]
    {rules : Y → OpenArmFreezeRules I D} {records : Y → I → D}
    (h : ObservedTests rules records) (S F : Finset I) (i : I) :
    MeasurableSet {y | i ∈ (rules y).step S (records y) F} := by
  have hSet : {y | i ∈ (rules y).step S (records y) F} = {y | i ∈ F} ∪
      ({y | i ∈ S} ∩ {y | (rules y).laterBad (records y) F i (records y i)}) := by
    ext y
    simp only [mem_ofPred_eq, mem_step, mem_union, mem_inter_iff]
  rw [hSet]
  exact (MeasurableSet.const _).union ((MeasurableSet.const _).inter (h.later F i))

omit [MeasurableSpace D] in
theorem ObservedTests.measurableSet_mem_frozenAt {Y : Type*} [MeasurableSpace Y]
    {rules : Y → OpenArmFreezeRules I D} {records : Y → I → D}
    (h : ObservedTests rules records) (S : Finset I) (n : ℕ) (i : I) :
    MeasurableSet {y | i ∈ (rules y).frozenAt S (records y) n} := by
  induction n generalizing i with
  | zero => exact h.measurableSet_mem_initial S i
  | succ n ih =>
    let B (F : Finset I) := {y | (rules y).frozenAt S (records y) n = F} ∩
      {y | i ∈ (rules y).step S (records y) F}
    have hB (F : Finset I) : MeasurableSet (B F) := by
      apply MeasurableSet.inter _ (h.measurableSet_mem_step S F i)
      exact measurableSet_finset_eq _ ih F
    have hSet : {y | i ∈ (rules y).frozenAt S (records y) (n + 1)} = ⋃ F, B F := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, B, mem_inter_iff, frozenAt]
      constructor
      · exact fun hd ↦ ⟨_, rfl, hd⟩
      · rintro ⟨F, hF, hd⟩
        exact hF.symm ▸ hd
    rw [hSet]
    exact MeasurableSet.iUnion hB

omit [MeasurableSpace D] in
theorem ObservedTests.measurableSet_final_eq {Y : Type*} [MeasurableSpace Y]
    {rules : Y → OpenArmFreezeRules I D} {records : Y → I → D}
    (h : ObservedTests rules records) (S F : Finset I) :
    MeasurableSet {y | (rules y).final S (records y) = F} :=
  measurableSet_finset_eq _ (h.measurableSet_mem_frozenAt S S.card) F

theorem measurableSet_mem_initial (h : R.MeasurableTests) (S : Finset I) (i : I) :
    MeasurableSet {d | i ∈ R.initial S d} := (h.observed).measurableSet_mem_initial S i

omit [Fintype I] in
theorem measurableSet_mem_step (h : R.MeasurableTests) (S F : Finset I) (i : I) :
    MeasurableSet {d | i ∈ R.step S d F} := (h.observed).measurableSet_mem_step S F i

theorem measurableSet_mem_frozenAt (h : R.MeasurableTests) (S : Finset I) (n : ℕ) (i : I) :
    MeasurableSet {d | i ∈ R.frozenAt S d n} := (h.observed).measurableSet_mem_frozenAt S n i

theorem measurableSet_frozenAt_eq (h : R.MeasurableTests) (S : Finset I) (n : ℕ) (F : Finset I) :
    MeasurableSet {d | R.frozenAt S d n = F} :=
  measurableSet_finset_eq _ (R.measurableSet_mem_frozenAt h S n) F

theorem measurableSet_final_eq (h : R.MeasurableTests) (S F : Finset I) :
    MeasurableSet {d | R.final S d = F} := R.measurableSet_frozenAt_eq h S S.card F

end Measurable
end
end BoseEinstein.OpenArmFreezeRules

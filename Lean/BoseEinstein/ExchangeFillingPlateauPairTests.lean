import BoseEinstein.ExchangeFillingNativePlateauOccupation

/-! Collision tests of the complete physical configuration restricted to a plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal

noncomputable section

variable {ι X : Type*} [Fintype ι]

/-- Counts at each point of a plateau determine whether it contains distinct labels
whose positions satisfy a prescribed pair relation. -/
def exchangePlateauPairPresent (R : X → X → Prop) (N : X → ℕ) : Prop :=
  ∃ a b, R a b ∧ if a = b then 2 ≤ N a else 0 < N a ∧ 0 < N b

theorem exchangePlateauPairPresent_iff (R : X → X → Prop) (x : ι → Option X) :
    exchangePlateauPairPresent R (fun z ↦ ∑ i, if x i = some z then 1 else 0) ↔
      ∃ i j a b, i ≠ j ∧ x i = some a ∧ x j = some b ∧ R a b := by
  let s (a : X) := (Finset.univ : Finset ι).filter fun i ↦ x i = some a
  have hCount (a : X) : (∑ i, if x i = some a then 1 else 0) = (s a).card := by
    simp only [s, Finset.card_filter]
  have hMem (i : ι) (a : X) : i ∈ s a ↔ x i = some a := by simp [s]
  unfold exchangePlateauPairPresent
  simp only [hCount]
  constructor
  · rintro ⟨a, b, hab, h⟩
    by_cases e : a = b
    · subst b
      simp only [ite_true] at h
      obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp h
      exact ⟨i, j, a, a, hij, (hMem i a).mp hi, (hMem j a).mp hj, hab⟩
    · simp only [e, ite_false] at h
      obtain ⟨i, hi⟩ := Finset.card_pos.mp h.1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp h.2
      have hi' := (hMem i a).mp hi
      have hj' := (hMem j b).mp hj
      have hij : i ≠ j := fun eq ↦ e (Option.some.inj (hi'.symm.trans (eq ▸ hj')))
      exact ⟨i, j, a, b, hij, hi', hj', hab⟩
  · rintro ⟨i, j, a, b, hij, hi, hj, hR⟩
    refine ⟨a, b, hR, ?_⟩
    by_cases e : a = b
    · subst b
      simp only [ite_true]
      exact Finset.one_lt_card_iff.mpr ⟨i, j, (hMem i a).mpr hi, (hMem j a).mpr hj, hij⟩
    · simp only [e, ite_false]
      exact ⟨Finset.card_pos.mpr ⟨i, (hMem i a).mpr hi⟩, Finset.card_pos.mpr ⟨j, (hMem j b).mpr hj⟩⟩

/-- The collision indicator is a measurable function of finitely many labeled positions. -/
theorem measurable_exchangePlateauPairPresent {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (lift : A → Z) (hLift : Measurable lift) {active : Set A} (hActive : MeasurableSet active)
    {R : Z → Z → Prop} (hR : MeasurableSet {z : Z × Z | R z.1 z.2}) :
    Measurable (fun (x : ι → A) ↦ if exchangePlateauPairPresent R (fun z ↦
      ∑ i, if (if x i ∈ active then some (lift (x i)) else none) = some z then 1 else 0)
      then (1 : ℝ) else 0) := by
  have hEq (x : ι → A) :
      exchangePlateauPairPresent R (fun z ↦
        ∑ i, if (if x i ∈ active then some (lift (x i)) else none) = some z then 1 else 0) ↔
      ∃ i j, i ≠ j ∧ x i ∈ active ∧ x j ∈ active ∧ R (lift (x i)) (lift (x j)) := by
    rw [exchangePlateauPairPresent_iff]
    have h (i : ι) (z : Z) :
        (if x i ∈ active then some (lift (x i)) else none) = some z ↔
          x i ∈ active ∧ lift (x i) = z := by
      by_cases hi : x i ∈ active <;> simp [hi]
    constructor
    · rintro ⟨i, j, a, b, hij, hi, hj, hab⟩
      obtain ⟨his, hia⟩ := (h i a).mp hi
      obtain ⟨hjs, hjb⟩ := (h j b).mp hj
      exact ⟨i, j, hij, his, hjs, hia.symm ▸ (hjb.symm ▸ hab)⟩
    · rintro ⟨i, j, hij, hi, hj, h⟩
      exact ⟨i, j, lift (x i), lift (x j), hij, by simp [hi], by simp [hj], h⟩
  simp_rw [hEq]
  apply Measurable.ite _ measurable_const measurable_const
  have hSet : {x : ι → A | ∃ i j, i ≠ j ∧ x i ∈ active ∧ x j ∈ active ∧ R (lift (x i)) (lift (x j))} =
      ⋃ i : ι, ⋃ j : ι, {x | i ≠ j} ∩ ((fun x ↦ x i) ⁻¹' active) ∩
        ((fun x ↦ x j) ⁻¹' active) ∩ ((fun x ↦ (lift (x i), lift (x j))) ⁻¹' {z | R z.1 z.2}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    tauto
  rw [hSet]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  exact (((MeasurableSet.const _).inter ((measurable_pi_apply i) hActive)).inter
    ((measurable_pi_apply j) hActive)).inter
      (((hLift.comp (measurable_pi_apply i)).prodMk (hLift.comp (measurable_pi_apply j))) hR)

end
end BoseEinstein

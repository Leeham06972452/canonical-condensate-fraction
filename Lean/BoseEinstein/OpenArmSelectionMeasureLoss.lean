import BoseEinstein.OpenArmSupportedSelection

/-! # Simultaneous losses under the augmented endpoint measure -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {J V X : Type*} [Fintype J] [Fintype V] [DecidableEq V] [MeasurableSpace X]

/-- For disjoint site candidate lists, selecting an arm from every list
uses one distinct arm per site. The restriction to simultaneous losses,
after forgetting the selected arms, is dominated by the specified factor
times the original endpoint law. -/
theorem openArm_measure_simultaneousSelectionLoss_le (η : Measure ((V → Bool) × X))
    (closed : Measure X) (c : ℝ≥0∞)
    (hJoint : ∀ R : Finset V, ((η.restrict {p | ∀ i ∈ R, p.1 i = true}).map Prod.snd) ≤
      c ^ R.card • closed)
    (candidates : J → Finset V) (hDisjoint : Pairwise fun i j ↦ Disjoint (candidates i) (candidates j))
    (K : ℕ) (hCount : ∀ j, (candidates j).card ≤ K) :
    ((η.restrict {p | ∀ j, ∃ i ∈ candidates j, p.1 i = true}).map Prod.snd) ≤
      ((K : ℝ≥0∞) * c) ^ Fintype.card J • closed := by
  classical
  let Choice := ∀ j, candidates j
  let arms (a : Choice) : Finset V := Finset.univ.image (fun j ↦ (a j).val)
  let covered (a : Choice) : Set ((V → Bool) × X) := {p | ∀ i ∈ arms a, p.1 i = true}
  let loss : Set ((V → Bool) × X) := {p | ∀ j, ∃ i ∈ candidates j, p.1 i = true}
  have hCard (a : Choice) : (arms a).card = Fintype.card J := by
    have hInj : Function.Injective (fun j ↦ (a j).val) := by
      intro i j h
      by_contra hne
      have hm : (a i).val ∈ candidates j := by
        change (a i).val = (a j).val at h
        rw [h]
        exact (a j).property
      exact (Finset.disjoint_left.mp (hDisjoint hne)) (a i).property hm
    exact (Finset.card_image_of_injective _ hInj).trans Finset.card_univ
  have hChoices : Fintype.card Choice ≤ K ^ Fintype.card J := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _j : J, K := Finset.prod_le_prod (fun j _ ↦ by simpa using hCount j)
      _ = _ := by simp
  apply Measure.le_iff.mpr
  intro T hT
  have hSource : MeasurableSet (Prod.snd ⁻¹' T : Set ((V → Bool) × X)) := measurable_snd hT
  have hCover : Prod.snd ⁻¹' T ∩ loss ⊆ ⋃ a : Choice, Prod.snd ⁻¹' T ∩ covered a := by
    rintro p ⟨hpT, hp⟩
    let a : Choice := fun j ↦ ⟨(hp j).choose, (hp j).choose_spec.1⟩
    refine mem_iUnion.mpr ⟨a, hpT, ?_⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hp j).choose_spec.2
  have hBound (a : Choice) : η (Prod.snd ⁻¹' T ∩ covered a) ≤
      c ^ Fintype.card J * closed T := by
    have h := hJoint (arms a) T
    change ((η.restrict (covered a)).map Prod.snd) T ≤ _ at h
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply hSource, Measure.smul_apply,
      smul_eq_mul, hCard] at h
    exact h
  change ((η.restrict loss).map Prod.snd) T ≤ _
  rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply hSource, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ η (⋃ a : Choice, Prod.snd ⁻¹' T ∩ covered a) := measure_mono hCover
    _ ≤ ∑' a : Choice, η (Prod.snd ⁻¹' T ∩ covered a) := measure_iUnion_le _
    _ ≤ ∑' _a : Choice, c ^ Fintype.card J * closed T := ENNReal.tsum_le_tsum hBound
    _ = (Fintype.card Choice : ℝ≥0∞) * (c ^ Fintype.card J * closed T) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((K : ℝ≥0∞) * c) ^ Fintype.card J * closed T := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul' (by exact_mod_cast hChoices) le_rfl

end
end BoseEinstein

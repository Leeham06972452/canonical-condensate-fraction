import BoseEinstein.OpenArmAugmentedSelectionEvent

/-! # Integrating simultaneous loss at several candidate sets -/

namespace BoseEinstein.OpenArmEndpointModel

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

noncomputable section

private theorem sum_selectionEvent_le {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    (w : (V → Bool) → ℝ) (hW : ∀ s, 0 ≤ w s) (event : (V → Bool) → Prop)
    (cand : J → Finset V) (hDisj : Pairwise fun j k ↦ Disjoint (cand j) (cand k))
    (K : ℕ) (hCard : ∀ j, (cand j).card ≤ K) {a : ℝ} (ha : 0 ≤ a)
    (hCover : ∀ s, event s → ∀ j, ∃ v ∈ cand j, s v = true)
    (hJoint : ∀ R : Finset V,
      (∑ s : V → Bool, if ∀ v ∈ R, s v = true then w s else 0) ≤ a ^ R.card * (∑ s, w s)) :
    (∑ s : V → Bool, if event s then w s else 0) ≤
      ((K : ℝ) * a) ^ Fintype.card J * (∑ s, w s) := by
  classical
  let Choice := ∀ j, ↥(cand j)
  let arms (c : Choice) := Finset.univ.image (fun j ↦ (c j : V))
  let inclusion (c : Choice) (s : V → Bool) := if ∀ v ∈ arms c, s v = true then w s else 0
  have hArms (c : Choice) : (arms c).card = Fintype.card J := by
    have hInj : Function.Injective (fun j ↦ (c j : V)) := by
      intro j k h
      by_contra hjk
      have hMem : (c j : V) ∈ cand k := by
        rw [show (c j : V) = (c k : V) from h]
        exact (c k).property
      exact Finset.disjoint_left.mp (hDisj hjk) (c j).property hMem
    dsimp only [arms]
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ]
  have hNum : Fintype.card Choice ≤ K ^ Fintype.card J := by
    rw [show Fintype.card Choice = ∏ j, (cand j).card by simp [Choice, Fintype.card_pi]]
    exact (Finset.prod_le_prod (fun j _ ↦ hCard j)).trans_eq (by simp)
  have hPos (c : Choice) (s : V → Bool) : 0 ≤ inclusion c s :=
    ite_nonneg (hW s) le_rfl
  have hSum (s : V → Bool) : (if event s then w s else 0) ≤ ∑ c, inclusion c s := by
    by_cases hs : event s
    · let c : Choice := fun j ↦ ⟨(hCover s hs j).choose, (hCover s hs j).choose_spec.1⟩
      have hC : ∀ v ∈ arms c, s v = true := by
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hCover s hs j).choose_spec.2
      simp only [ite_eq_left hs, ← show inclusion c s = w s from ite_eq_left hC]
      exact Finset.single_le_sum (fun c _ ↦ hPos c s) (Finset.mem_univ c)
    · exact (ite_eq_right hs).trans_le (Finset.sum_nonneg (fun c _ ↦ hPos c s))
  calc
    _ ≤ ∑ s, ∑ c, inclusion c s := Finset.sum_le_sum fun s _ ↦ hSum s
    _ = ∑ c, ∑ s, inclusion c s := Finset.sum_comm
    _ ≤ ∑ _c : Choice, a ^ Fintype.card J * (∑ s, w s) := by
      apply Finset.sum_le_sum
      intro c _
      rw [← hArms c]
      exact hJoint (arms c)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNum) (by
        exact mul_nonneg (pow_nonneg ha _) (Finset.sum_nonneg fun s _ ↦ hW s))

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Fintype V] [DecidableEq V] [DecidableEq E]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- In the actual positive expansion an event requiring a selected arm
from each of several disjoint candidate sets has the product loss bound.
Both candidates and the event can depend on the exposed data. -/
theorem augmentedExteriorMeasure_apply_le_of_candidate_losses {J : Type*} [Fintype J]
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ z e, e ∈ (m z).edges → ((m z).ends e).card = 2)
    (hDegree : ∀ z a, ((m z).edges.filter fun e ↦ a ∈ (m z).ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (hMean : ∀ z u, base (z, u) ≠ 0 → ∀ e ∈ (m z).edges,
      (∫ a, (m z).deficit e (fun j ↦ a j.val) ∂(m z).sample u) ≤ ε)
    (S : Set (Z × ((V → Bool) × (I → X)))) (hS : MeasurableSet S)
    (cand : Z × (I → X) → J → Finset V) (K : ℕ)
    (hDisj : ∀ p, base p ≠ 0 → Pairwise fun j k ↦ Disjoint (cand p j) (cand p k))
    (hCard : ∀ p, base p ≠ 0 → ∀ j, (cand p j).card ≤ K)
    (hCover : ∀ p, base p ≠ 0 → ∀ s, (p.1, s, p.2) ∈ S → ∀ j, ∃ v ∈ cand p j, s v = true) :
    (augmentedExteriorMeasure m ν q base) S ≤ ENNReal.ofReal (((K : ℝ) * (3 * q)) ^ Fintype.card J) *
      (ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).interactionWeight p.2))) Set.univ := by
  have hPoint (p : Z × (I → X)) (hB : base p ≠ 0) := by
    have : IsMarkovKernel (m p.1).sample := (m p.1).markov
    exact openArmInteractionExpansion_positive_and_joint_inclusion (m p.1).ends (m p.1).edges
      (hEnds p.1) Δ (hDegree p.1) (m p.1).deficit (m p.1).measurable_deficit
      (fun v (a : (i : V) → A i) ↦ a v) (fun v ↦ measurable_pi_apply v) ((m p.1).independent p.2)
      (fun e a ↦ (m p.1).deficit_nonneg e _) (fun e a ↦ (m p.1).deficit_le_one e _)
      hε hq hq₁ hScale hqSmall (hMean p.1 p.2 hB)
  have hW (p : Z × (I → X)) (hB : base p ≠ 0) (s : V → Bool) :
      0 < (m p.1).selectionWeight q s p.2 := by
    unfold selectionWeight cuttingLabelProbability
    refine mul_pos (Finset.prod_pos fun _ _ ↦ ?_) ((hPoint p hB).2.1 s)
    split
    · exact hq
    · linarith
  apply augmentedExteriorMeasure_apply_le_of_selection_loss m ν q base hBase hSel S hS
    (by positivity) (fun p hB s ↦ (hW p hB s).le)
  intro p hB
  have hZ : 0 < ∑ s, (m p.1).selectionWeight q s p.2 :=
    Finset.sum_pos (fun s _ ↦ hW p hB s) Finset.univ_nonempty
  have hSum : (∑ s, (m p.1).selectionWeight q s p.2) = (m p.1).interactionWeight p.2 :=
    (hPoint p hB).1
  rw [← hSum]
  exact sum_selectionEvent_le (fun s ↦ (m p.1).selectionWeight q s p.2) (fun s ↦ (hW p hB s).le)
    (fun s ↦ (p.1, s, p.2) ∈ S) (cand p) (hDisj p hB) K (hCard p hB) (by positivity)
    (hCover p hB) (fun R ↦ (div_le_iff₀ hZ).mp ((hPoint p hB).2.2 R))

end
end BoseEinstein.OpenArmEndpointModel

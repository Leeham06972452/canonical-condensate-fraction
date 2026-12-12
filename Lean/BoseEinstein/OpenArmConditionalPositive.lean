import BoseEinstein.OpenArmConditionalActivity
import BoseEinstein.OpenArmMatchingActivity

/-!
# Positive expansion and joint inclusion for interacting arms

Independent arm laws with uniformly small pair deficits satisfy the
exact positive Bernoulli expansion. The degree bound determines how
small the Bernoulli parameter has to be.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [MeasurableSpace Ω]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
/-- The averaged mutual interaction is an expansion with positive
Bernoulli coefficients. Under the reweighted law, inclusion of a
prescribed family of arms has probability at most `(3 * q)` to the
power of its cardinality. -/
theorem openArmInteractionExpansion_positive_and_joint_inclusion
    (ends : E → Finset V) (edges : Finset E) (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (Δ : ℕ) (hDegree : ∀ a, (edges.filter fun e ↦ a ∈ ends e).card ≤ Δ)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (h₀ : ∀ e ω, 0 ≤ armDeficit ends d X e ω)
    (h₁ : ∀ e ω, armDeficit ends d X e ω ≤ 1)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1)))
    (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hMean : ∀ e ∈ edges, (∫ ω, armDeficit ends d X e ω ∂μ) ≤ ε) :
    let moment := fun F : Finset E ↦ ∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ
    let W := armInteractionExpansion edges (openArmSupport ends) q moment
    let probability := cuttingLabelProbability (fun _ : V ↦ q)
    (∑ s : V → Bool, probability s * W s) = (∫ ω, ∏ e ∈ edges, (1 - armDeficit ends d X e ω) ∂μ) ∧
      (∀ s, 0 < W s) ∧
      ∀ R : Finset V,
        (∑ s : V → Bool, if ∀ i ∈ R, s i = true then probability s * W s else 0) /
          (∑ s : V → Bool, probability s * W s) ≤ (3 * q) ^ R.card := by
  let moment := fun F : Finset E ↦ ∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ
  let coefficient := openArmInteractionCoefficient ends q moment
  let partition := openArmPartition ends edges coefficient
  let activity := openArmComponentWeight ends edges coefficient
  have hDeficit (e : E) : Measurable (armDeficit ends d X e) :=
    (hd e).comp (measurable_pi_iff.mpr (fun i ↦ hX i.val))
  have hExpansion :
      (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s *
        armInteractionExpansion edges (openArmSupport ends) q moment s) =
        ∫ ω, ∏ e ∈ edges, (1 - armDeficit ends d X e ω) ∂μ :=
    sum_bernoulliArmInteractionExpansion_eq_integral μ edges (openArmSupport ends) hq.ne'
      (armDeficit ends d X) hDeficit h₀ h₁
  have hEmpty : partition ∅ = 1 := by
    rw [show partition ∅ = coefficient ∅ from
      openArmPartition_empty ends edges
        (fun e he ↦ Finset.card_pos.mp (by rw [hEnds e he]; decide)) coefficient]
    simp [coefficient, openArmInteractionCoefficient, moment, openArmSupport]
  have hRec (D : Finset V) (i : V) :
      partition D - partition (D.erase i) =
        ∑ S ∈ componentSupports D i, activity S * partition (D \ S) :=
    openArm_deficitPartition_sub_erase ends edges hEnds d hd X hX hIndep q D i
  have hSmall (D : Finset V) (i : V) :
      (∑ S ∈ componentSupports D i, |activity S| * (2 : ℝ) ^ (S.card - 1)) ≤ 1 / 2 :=
    openArmComponentWeight_small_of_degree ends edges hEnds Δ hDegree coefficient hq.le hqSmall
      (fun F hF ↦ openArmInteractionCoefficient_abs_le_of_degree_bound
        ends edges hEnds Δ hDegree d hd X hX hIndep h₀ h₁ hε hq (by linarith)
        hScale hMean F hF) D i
  have hSelected (s : V → Bool) :
      partition (selectedArmLabels s) = armInteractionExpansion edges (openArmSupport ends) q moment s :=
    openArmPartition_selectedArmLabels ends edges q moment s
  dsimp only
  refine ⟨hExpansion, ?_, ?_⟩
  · intro s
    rw [← hSelected s]
    exact (componentPartition_pos_and_deletion_bound partition activity hEmpty
      (fun D i _ ↦ hRec D i) (fun D i _ ↦ hSmall D i) (selectedArmLabels s)).1
  · intro R
    let inclusion (W : (V → Bool) → ℝ) :=
      (∑ s : V → Bool, if ∀ i ∈ R, s i = true then
        cuttingLabelProbability (fun _ : V ↦ q) s * W s else 0) /
        (∑ s : V → Bool, cuttingLabelProbability (fun _ : V ↦ q) s * W s)
    change inclusion (armInteractionExpansion edges (openArmSupport ends) q moment) ≤ _
    rw [← funext hSelected]
    exact armSelection_inclusionProbability_le_of_componentExpansion hq.le hq₁ partition activity
      hEmpty (fun D i _ ↦ hRec D i) (fun D i _ ↦ hSmall D i) R

end
end BoseEinstein

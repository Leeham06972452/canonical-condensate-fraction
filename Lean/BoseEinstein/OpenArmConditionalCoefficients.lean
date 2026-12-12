import BoseEinstein.OpenArmConditionalComponents
import BoseEinstein.OpenArmConditionalMoments
import BoseEinstein.ArmSelectionBound

/-!
# Connected activities for the Bernoulli arm expansion

The signed interaction moment with the inverse Bernoulli probability
factors over components with disjoint arm support. This identifies the
coefficients in the Bernoulli expansion with the component partition.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {V E Ω : Type*} [DecidableEq V] [DecidableEq E] [MeasurableSpace Ω]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω}

/-- The signed moment of an edge family divided by the probability that
every incident arm is selected. -/
def openArmInteractionCoefficient (ends : E → Finset V) (q : ℝ)
    (moment : Finset E → ℝ) (F : Finset E) : ℝ :=
  (-1 : ℝ) ^ F.card * (q ^ (openArmSupport ends F).card)⁻¹ * moment F

omit [DecidableEq E] in
/-- The edge expansion on the selected set equals the Bernoulli
interaction expansion. -/
theorem openArmPartition_selectedArmLabels [Fintype V] (ends : E → Finset V) (edges : Finset E)
    (q : ℝ) (moment : Finset E → ℝ) (s : V → Bool) :
    openArmPartition ends edges (openArmInteractionCoefficient ends q moment) (selectedArmLabels s) =
      armInteractionExpansion edges (openArmSupport ends) q moment s := by
  classical
  simp [openArmPartition, openArmEdgeSubsets, Finset.sum_filter, selectedArmLabels,
    Finset.subset_iff, armInteractionExpansion, openArmInteractionCoefficient]

/-- The signed and rescaled moments of disjoint arm supports
multiply, since edge counts, arm counts, and moments factor. -/
theorem openArmInteractionCoefficient_union (ends : E → Finset V) (q : ℝ)
    (moment : Finset E → ℝ) (F G : Finset E)
    (hEdges : Disjoint F G)
    (hArms : Disjoint (openArmSupport ends F) (openArmSupport ends G))
    (hMoment : moment (F ∪ G) = moment F * moment G) :
    openArmInteractionCoefficient ends q moment (F ∪ G) =
      openArmInteractionCoefficient ends q moment F *
        openArmInteractionCoefficient ends q moment G := by
  rw [openArmInteractionCoefficient, openArmInteractionCoefficient, openArmInteractionCoefficient]
  rw [Finset.card_union_of_disjoint hEdges, openArmSupport_union,
    Finset.card_union_of_disjoint hArms, pow_add, pow_add, mul_inv_rev, hMoment]
  ring

/-- For independent arms the individual defect moments give the exact
connected-component deletion recurrence. -/
theorem openArm_deficitPartition_sub_erase (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (q : ℝ) (D : Finset V) (i : V) :
    let coefficient := openArmInteractionCoefficient ends q
      (fun F ↦ ∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ)
    openArmPartition ends edges coefficient D - openArmPartition ends edges coefficient (D.erase i) =
      ∑ S ∈ componentSupports D i,
        openArmComponentWeight ends edges coefficient S * openArmPartition ends edges coefficient (D \ S) := by
  dsimp only
  apply openArmPartition_sub_erase ends edges hEnds
  intro F G hF _ hSep
  have hDisj : Disjoint F G := openArmEdges_disjoint_of_supports_disjoint
    (fun e he ↦ Finset.card_pos.mp (by rw [hEnds e (hF he)]; decide)) hSep
  apply openArmInteractionCoefficient_union ends q _ F G hDisj hSep
  exact integral_armDeficit_prod_union_eq_of_disjoint_supports ends d hd X hX hIndep F G hDisj hSep

end
end BoseEinstein

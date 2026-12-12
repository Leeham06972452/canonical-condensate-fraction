import BoseEinstein.OpenArmSupportedSelection

/-! # Positive selection with the exterior record still random -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

noncomputable section

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Fintype V] [DecidableEq V]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Record the selected arms on each random exterior/endpoint fiber. -/
def OpenArmEndpointModel.augmentedExteriorMeasure (m : Z → OpenArmEndpointModel I X V E A)
    (ν : Measure (Z × (I → X))) (q : ℝ) (base : Z × (I → X) → ℝ≥0∞) :
    Measure (Z × ((V → Bool) × (I → X))) :=
  ∑ s : V → Bool, (ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))).map
    (fun p ↦ (p.1, s, p.2))

/-- Forgetting the expansion selection restores the original interacting
joint measure, including its random exterior variable. The mean deficit
bound and positivity are used only on the support of the base density. -/
theorem OpenArmEndpointModel.augmentedExteriorMeasure_map_forget [DecidableEq E]
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ z e, e ∈ (m z).edges → ((m z).ends e).card = 2)
    (hDegree : ∀ z a, ((m z).edges.filter fun e ↦ a ∈ (m z).ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (hMean : ∀ z u, base (z, u) ≠ 0 → ∀ e ∈ (m z).edges,
      (∫ a, (m z).deficit e (fun j ↦ a j.val) ∂(m z).sample u) ≤ ε) :
    (OpenArmEndpointModel.augmentedExteriorMeasure m ν q base).map (fun p ↦ (p.1, p.2.2)) =
      ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((m p.1).interactionWeight p.2)) := by
  classical
  let G (s : V → Bool) (p : Z × (I → X)) := base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2)
  let forget (p : Z × ((V → Bool) × (I → X))) := (p.1, p.2.2)
  have hForget : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hMap (s : V → Bool) :
      ((ν.withDensity (G s)).map (fun p ↦ (p.1, s, p.2))).map forget = ν.withDensity (G s) := by
    rw [Measure.map_map hForget (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))]
    exact Measure.map_id
  change (∑ s, (ν.withDensity (G s)).map (fun p ↦ (p.1, s, p.2))).map forget = _
  rw [Measure.map_finset_sum' hForget.aemeasurable]
  simp_rw [hMap]
  have hG (s : V → Bool) : Measurable (G s) := hBase.mul (hSel s).ennreal_ofReal
  rw [← Measure.sum_fintype, ← withDensity_tsum hG]
  congr 1
  funext p
  simp only [tsum_fintype, Finset.sum_apply, G]
  by_cases hp : base p = 0
  · simp [hp]
  have : IsMarkovKernel (m p.1).sample := (m p.1).markov
  have h := openArmInteractionExpansion_positive_and_joint_inclusion (m p.1).ends (m p.1).edges
    (hEnds p.1) Δ (hDegree p.1) (m p.1).deficit (m p.1).measurable_deficit
    (fun j (a : (i : V) → A i) ↦ a j) (fun j ↦ measurable_pi_apply j) ((m p.1).independent p.2)
    (fun e a ↦ (m p.1).deficit_nonneg e _) (fun e a ↦ (m p.1).deficit_le_one e _)
    hε hq hq₁ hScale hqSmall (hMean p.1 p.2 hp)
  have hNonneg (s : V → Bool) : 0 ≤ (m p.1).selectionWeight q s p.2 := by
    unfold OpenArmEndpointModel.selectionWeight
    refine mul_nonneg ?_ (h.2.1 s).le
    unfold cuttingLabelProbability
    apply Finset.prod_nonneg
    intro j _
    split_ifs <;> linarith
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hNonneg s)]
  exact congrArg (fun x : ℝ ↦ base p * ENNReal.ofReal x) h.1

end
end BoseEinstein

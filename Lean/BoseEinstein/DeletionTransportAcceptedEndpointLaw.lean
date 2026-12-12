import BoseEinstein.DeletionTransportCommonAcceptedLaw
import BoseEinstein.DeletionTransportRouteLabelLaw

/-! # Endpoint label laws under the common acceptance restriction -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Every environment carrying accepted mass has adequate intensity at
both endpoints, regardless of the acceptance probability. -/
theorem ae_deletionCommonAcceptedEnvironment_intensity {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {e δ : ℝ} {a b accept : E → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hAccept : Measurable accept) :
    ∀ᵐ y ∂deletionCommonAcceptedEnvironment ν e δ a b accept,
      δ / 2 ≤ a y ∧ δ / 2 ≤ b y := by
  classical
  let w (y : E) := ENNReal.ofReal (commonDeletionWeight e δ (a y) (b y) * accept y)
  have hw : Measurable w := ((measurable_commonDeletionWeight ha hb).mul hAccept).ennreal_ofReal
  change ∀ᵐ y ∂ν.withDensity w, δ / 2 ≤ a y ∧ δ / 2 ≤ b y
  rw [ae_withDensity_iff hw]
  filter_upwards with y h
  by_cases hMin : δ / 2 ≤ min (a y) (b y)
  · exact le_min_iff.mp hMin
  · have hz : w y = 0 := by
      change ENNReal.ofReal (commonDeletionWeight e δ (a y) (b y) * accept y) = 0
      rw [commonDeletionWeight, ite_eq_right hMin, zero_mul, ENNReal.ofReal_zero]
    exact False.elim (h hz)

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]

/-- The accepted intensity cutoff makes the actual terminal label PMF
well-defined and gives its inverse-side atom bound. -/
theorem deletionEndpointLabelLaw_of_commonAcceptedWeight
    (μ : Measure X) [IsFiniteMeasure μ] (labels₁ labels₂ : Finset I)
    (U V : Set X) (f₁ f₂ : I → X → ℝ)
    {α r c G e δ accept : ℝ} (hα : 0 < α) (hr : 0 < r) (hc : 0 < c)
    (hG : 0 ≤ G) (hδ : 0 < δ)
    (hU : 0 < μ.real U) (hV : 0 < μ.real V) (hScale : c * r ≤ α * r ^ 3)
    (hInt₁ : ∀ i ∈ labels₁, Integrable (f₁ i) μ)
    (hInt₂ : ∀ i ∈ labels₂, Integrable (f₂ i) μ)
    (hf₁ : ∀ i ∈ labels₁, ∀ᵐ x ∂μ, 0 ≤ f₁ i x)
    (hf₂ : ∀ i ∈ labels₂, ∀ᵐ x ∂μ, 0 ≤ f₂ i x)
    (hUp₁ : ∀ i ∈ labels₁, ∀ᵐ x ∂μ, f₁ i x ≤ G / r ^ 3)
    (hUp₂ : ∀ i ∈ labels₂, ∀ᵐ x ∂μ, f₂ i x ≤ G / r ^ 3)
    (hAccepted : 0 < commonDeletionWeight e δ (deletionEndpointIntensity (μ := μ) labels₁ U α f₁)
      (deletionEndpointIntensity (μ := μ) labels₂ V α f₂) * accept) :
    ∃ P₁ P₂ : PMF I, P₁.support ⊆ (labels₁ : Set I) ∧ P₂.support ⊆ (labels₂ : Set I) ∧
      (∀ i, P₁.toMeasure.real {i} = deletionEndpointLabelProbability (μ := μ) labels₁ U f₁ i) ∧
      (∀ i, P₂.toMeasure.real {i} = deletionEndpointLabelProbability (μ := μ) labels₂ V f₂ i) ∧
      (∀ i, P₁.toMeasure.real {i} ≤ (2 * G / (δ * c)) / r) ∧
      (∀ i, P₂.toMeasure.real {i} ≤ (2 * G / (δ * c)) / r) := by
  let L₁ := deletionEndpointIntensity (μ := μ) labels₁ U α f₁
  let L₂ := deletionEndpointIntensity (μ := μ) labels₂ V α f₂
  have hMin : δ / 2 ≤ min L₁ L₂ := by
    by_contra hn
    have hzero : commonDeletionWeight e δ L₁ L₂ = 0 := by simp [commonDeletionWeight, hn]
    change 0 < commonDeletionWeight e δ L₁ L₂ * accept at hAccepted
    rw [hzero, zero_mul] at hAccepted
    exact lt_irrefl 0 hAccepted
  rcases le_min_iff.mp hMin with ⟨h₁, h₂⟩
  have hMass₁ : 0 < ∑ i ∈ labels₁, ∫ x in U, f₁ i x ∂μ :=
    (mul_pos (half_pos hδ) (mul_pos hα hU)).trans_le
      ((le_div_iff₀ (mul_pos hα hU)).mp h₁)
  have hMass₂ : 0 < ∑ i ∈ labels₂, ∫ x in V, f₂ i x ∂μ :=
    (mul_pos (half_pos hδ) (mul_pos hα hV)).trans_le
      ((le_div_iff₀ (mul_pos hα hV)).mp h₂)
  have hNonneg₁ (i : I) (hi : i ∈ labels₁) : 0 ≤ ∫ x in U, f₁ i x ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hf₁ i hi))
  have hNonneg₂ (i : I) (hi : i ∈ labels₂) : 0 ≤ ∫ x in V, f₂ i x ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hf₂ i hi))
  refine ⟨deletionEndpointLabelLaw μ labels₁ U f₁ hMass₁ hNonneg₁,
    deletionEndpointLabelLaw μ labels₂ V f₂ hMass₂ hNonneg₂,
    support_deletionEndpointLabelLaw_subset μ _ _ _ _ _, support_deletionEndpointLabelLaw_subset μ _ _ _ _ _,
    deletionEndpointLabelLaw_real_singleton μ _ _ _ _ _, deletionEndpointLabelLaw_real_singleton μ _ _ _ _ _, ?_, ?_⟩
  · exact deletionEndpointLabelLaw_atom_le μ _ _ _ _ _ hα hr hc hG hδ hU hScale hInt₁ hUp₁ h₁
  · exact deletionEndpointLabelLaw_atom_le μ _ _ _ _ _ hα hr hc hG hδ hV hScale hInt₂ hUp₂ h₂

end
end BoseEinstein

import BoseEinstein.DeletionTransportProjectedTV
import BoseEinstein.DeletionTransportAveragedProjection

/-! # Combining the centered errors and the comparison of accepted draws -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {D X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Summing with common probability weights preserves a bound uniform
over the draw. The weights may also carry a common acceptance loss. -/
theorem deletionWeightedMixture_totalVariation_le (s : Finset D) (w : D → ℝ)
    (P Q : D → SignedMeasure X) (δ : ℝ≥0∞)
    (hw : ∀ d ∈ s, 0 ≤ w d) (hMass : ∑ d ∈ s, w d ≤ 1)
    (hTV : ∀ d ∈ s, (P d - Q d).totalVariation Set.univ ≤ δ) :
    ((∑ d ∈ s, w d • P d) - ∑ d ∈ s, w d • Q d).totalVariation Set.univ ≤ δ := by
  apply (deletionMixture_totalVariation_le s w P Q (fun _ ↦ δ) hw hTV).trans
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hMass) (by positivity : 0 ≤ δ)).trans_eq (by simp)

/-- Apply the two centered likelihood errors and the comparison of the
two transported mixtures on their common remainder space. -/
theorem deletionAcceptedMixtures_totalVariation_le
    (s : Finset D) (w : D → ℝ) (P Q : SignedMeasure X)
    (T₁ T₂ : D → SignedMeasure X) {ε₁ ε₂ δ : ℝ≥0∞}
    (hw : ∀ d ∈ s, 0 ≤ w d) (hMass : ∑ d ∈ s, w d ≤ 1)
    (hFirst : (P - ∑ d ∈ s, w d • T₁ d).totalVariation Set.univ ≤ ε₁)
    (hLast : ((∑ d ∈ s, w d • T₂ d) - Q).totalVariation Set.univ ≤ ε₂)
    (hPaired : ∀ d ∈ s, (T₁ d - T₂ d).totalVariation Set.univ ≤ δ) :
    (P - Q).totalVariation Set.univ ≤ ε₁ + δ + ε₂ :=
  deletionTransport_totalVariation_le _ _ _ _ hFirst hLast
    (deletionWeightedMixture_totalVariation_le s w T₁ T₂ δ hw hMass hPaired)

/-- A common family of measurable relabelings preserves the centered
second-moment bound after projection. -/
theorem deletionCenteredMixture_projectedTotalVariation_le
    (s : Finset D) (w : D → ℝ) (φ : D → X → Y) (hφ : ∀ d ∈ s, Measurable (φ d))
    (hw : ∀ d ∈ s, 0 ≤ w d) (hMass : ∑ d ∈ s, w d ≤ 1)
    {π : Measure X} [IsProbabilityMeasure π] {R : X → ℝ} {C p : ℝ}
    (hR : Integrable R π) (hSquare : Integrable (fun x ↦ (R x - p) ^ 2) π)
    (hBound : (∫ x, (R x - p) ^ 2 ∂π) ≤ C) :
    SignedMeasure.totalVariation ((∑ d ∈ s, w d • (π.withDensityᵥ R).map (φ d)) -
      ∑ d ∈ s, w d • (π.withDensityᵥ (fun _ ↦ p)).map (φ d)) Set.univ ≤
        ENNReal.ofReal (Real.sqrt C) := by
  apply deletionWeightedMixture_totalVariation_le s w _ _ _ hw hMass
  intro d hd
  apply (deletionProjected_totalVariation_le (hφ d hd) hR (integrable_const _)).trans
  apply ENNReal.ofReal_le_ofReal
  have hLp : MemLp (fun x ↦ R x - p) 2 π :=
    (memLp_two_iff_integrable_sq (hR.sub (integrable_const _)).aestronglyMeasurable).mpr hSquare
  exact (integral_abs_le_sqrt_secondMoment hLp).trans (Real.sqrt_le_sqrt hBound)

end
end BoseEinstein

import BoseEinstein.DeletionTransportProjectedTV
import BoseEinstein.DeletionTransportSecondMoment

/-! # Projecting the accepted-draw second moment to the remainder law -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y D : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- For two integrable densities the total mass of the signed difference is
the integral of their absolute difference. -/
theorem deletionTotalVariation_withDensityVec_eq {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    SignedMeasure.totalVariation (μ.withDensityᵥ f - μ.withDensityᵥ g) univ =
      ENNReal.ofReal (∫ x, |f x - g x| ∂μ) := by
  have hDiff : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
  rw [← withDensityᵥ_sub' hf hg, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_withDensityᵥ hDiff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa only [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_enorm hDiff).symm

/-- The second moment across accepted draws controls the pushed-forward mixture
relative to the original law weighted by the common acceptance probability. The
projection is fixed across draws after the distinguished label has been chosen. -/
theorem averagedDeletionLikelihood_projectedTotalVariation_le [IsProbabilityMeasure μ]
    (s : Finset D) (w : D → ℝ) (R : D → X → ℝ)
    (hWeight : ∀ d ∈ s, 0 ≤ w d)
    (hInt : ∀ d ∈ s, Integrable (R d) μ)
    (hMean : ∀ d ∈ s, ∫ x, R d x ∂μ = 1)
    (hPair : ∀ d ∈ s, ∀ e ∈ s, Integrable (fun x ↦ R d x * R e x) μ)
    (I : D → D → ℝ) {z κ C : ℝ} (hκ : 0 < κ) (hz₀ : 0 ≤ z) (hzκ : z ≤ κ)
    (hOverlap : ∀ d ∈ s, ∀ e ∈ s, (∫ x, R d x * R e x ∂μ) ≤ Real.exp (z * I d e))
    (hMoment : (∑ d ∈ s, ∑ e ∈ s, (w d * w e) * (Real.exp (κ * I d e) - 1)) ≤ C)
    {φ : X → Y} (hφ : Measurable φ) :
    SignedMeasure.totalVariation
      ((μ.withDensityᵥ (averagedDeletionLikelihood s w R)).map φ -
        (μ.withDensityᵥ (fun _ ↦ ∑ d ∈ s, w d)).map φ) univ ≤
      ENNReal.ofReal (Real.sqrt ((z / κ) * C)) := by
  have hMix : Integrable (averagedDeletionLikelihood s w R) μ := by
    unfold averagedDeletionLikelihood
    exact integrable_finsetSum _ (fun d hd ↦ (hInt d hd).const_mul (w d))
  exact (deletionProjected_totalVariation_le hφ hMix (integrable_const _)).trans
    (ENNReal.ofReal_le_ofReal (averagedDeletionLikelihood_massError_le s w R
      hWeight hInt hMean hPair I hκ hz₀ hzκ hOverlap hMoment))

/-- The transport error is bounded by the two likelihood replacement errors
and the comparison error of the two tilted, projected laws. -/
theorem deletionTransport_totalVariation_le (P Q P' Q' : SignedMeasure X)
    {ε₁ ε₂ ε : ℝ≥0∞}
    (h₁ : (P - P').totalVariation univ ≤ ε₁)
    (h₂ : (Q' - Q).totalVariation univ ≤ ε₂)
    (h : (P' - Q').totalVariation univ ≤ ε) :
    (P - Q).totalVariation univ ≤ ε₁ + ε + ε₂ := by
  simp only [SignedMeasure.totalVariation_eq_variation] at *
  have hSplit : P - Q = (P - P') + (P' - Q') + (Q' - Q) := by abel
  have hAdd (A B : SignedMeasure X) : (A + B).variation univ ≤ A.variation univ + B.variation univ :=
    (VectorMeasure.variation_add_le univ).trans_eq (Measure.add_apply _ _ _)
  rw [hSplit]
  exact (hAdd _ _).trans (add_le_add ((hAdd _ _).trans (add_le_add h₁ h)) h₂)

end
end BoseEinstein

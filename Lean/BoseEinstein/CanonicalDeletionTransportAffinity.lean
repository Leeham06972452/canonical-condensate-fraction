import BoseEinstein.CanonicalDeletionEndpointAffinity
import BoseEinstein.DeletionTransportAveragedProjection

/-! # The affinity estimate in terms of signed remainder measures -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The endpoint intensity and transport bounds can be stated directly on their
projected signed measures. Their total mass errors control the affinity of the
two true deletion densities on the common remainder space. -/
theorem deletionAffinity_ge_of_transport_totalVariation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g f' g' fTransport gTransport : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable f' μ) (hg' : Integrable g' μ)
    (hfT : Integrable fTransport μ) (hgT : Integrable gTransport μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g)
    (hDomF : fTransport ≤ᵐ[μ] f') (hDomG : gTransport ≤ᵐ[μ] g')
    {m εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : m ≤ ∫ x, fTransport x ∂μ) (hMassG : m ≤ ∫ x, gTransport x ∂μ)
    (hErrF : SignedMeasure.totalVariation (μ.withDensityᵥ f - μ.withDensityᵥ f') univ ≤
      ENNReal.ofReal εF)
    (hErrG : SignedMeasure.totalVariation (μ.withDensityᵥ g - μ.withDensityᵥ g') univ ≤
      ENNReal.ofReal εG)
    (hErrT : SignedMeasure.totalVariation (μ.withDensityᵥ fTransport - μ.withDensityᵥ gTransport)
      univ ≤ ENNReal.ofReal εT) :
    m - εT / 2 - εF - εG ≤ densityAffinity μ f g := by
  rw [deletionTotalVariation_withDensityVec_eq hf hf'] at hErrF
  rw [deletionTotalVariation_withDensityVec_eq hg hg'] at hErrG
  rw [deletionTotalVariation_withDensityVec_eq hfT hgT] at hErrT
  exact deletionAffinity_ge_of_transport hf hg hf' hg' hfT hgT hf₀ hg₀ hDomF hDomG hMassF hMassG
    ((ENNReal.ofReal_le_ofReal_iff hεF).mp hErrF) ((ENNReal.ofReal_le_ofReal_iff hεG).mp hErrG)
    ((ENNReal.ofReal_le_ofReal_iff hεT).mp hErrT)

end
end BoseEinstein

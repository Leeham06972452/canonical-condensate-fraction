import BoseEinstein.DeletionTransportRouteMixtureVariation

/-! # The accepted law only needs readouts on supported route atoms -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]
  [Fintype D] [MeasurableSingletonClass D]

/-- Extend the route-indexed readout to the rejection and invalid label outcomes. -/
def deletionSupportedRouteReadout (valid : D → Prop) [DecidablePred valid]
    (K : ∀ d, valid d → Kernel E Y) (fallback : Kernel E Y) (d : D) : Kernel E Y :=
  if h : valid d then K d h else fallback

instance isMarkovKernel_deletionSupportedRouteReadout (valid : D → Prop) [DecidablePred valid]
    (K : ∀ d, valid d → Kernel E Y) [∀ d h, IsMarkovKernel (K d h)]
    (fallback : Kernel E Y) [IsMarkovKernel fallback] (d : D) :
    IsMarkovKernel (deletionSupportedRouteReadout valid K fallback d) := by
  unfold deletionSupportedRouteReadout
  split <;> infer_instance

/-- Compare fine conditionals on valid routes with a shared fallback elsewhere. -/
theorem deletionSupportedRouteReadout_totalVariation_le
    (μ : Measure E) [IsFiniteMeasure μ] (R : Kernel E D) [IsMarkovKernel R]
    {A : Set (E × D)} (hA : MeasurableSet A)
    (valid : D → Prop) [DecidablePred valid]
    (K L : ∀ d, valid d → Kernel E Y) [∀ d h, IsMarkovKernel (K d h)] [∀ d h, IsMarkovKernel (L d h)]
    (fallback : Kernel E Y) [IsMarkovKernel fallback] (ε : ℝ≥0∞)
    (hε : ∀ d h, (((K d h ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure -
        ((L d h ∘ₘ μ.withDensity (deletionAcceptedRouteAtom R A d))).toSignedMeasure).totalVariation univ ≤
          ε * (μ.withDensity (deletionAcceptedRouteAtom R A d)) univ) :
    let P := (μ ⊗ₘ R).restrict A
    let read₁ := deletionRouteKernel (deletionSupportedRouteReadout valid K fallback)
    let read₂ := deletionRouteKernel (deletionSupportedRouteReadout valid L fallback)
    ((read₁ ∘ₘ P).toSignedMeasure - (read₂ ∘ₘ P).toSignedMeasure).totalVariation univ ≤ ε * P univ := by
  intro P read₁ read₂
  apply deletionRouteKernel_comp_accepted_totalVariation_le_of_uniformAtomVariation μ R hA
  intro d
  by_cases h : valid d
  · simpa only [deletionSupportedRouteReadout, dite_eq_left h] using hε d h
  · simp [deletionSupportedRouteReadout, h, SignedMeasure.totalVariation_eq_variation]

end
end BoseEinstein

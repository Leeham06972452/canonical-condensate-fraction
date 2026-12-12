import BoseEinstein.OpenArmCanonicalClosedEndpoint
import BoseEinstein.OpenArmSupportedSelection

/-! # Augmenting the physical endpoint weight on its support -/

namespace BoseEinstein.OpenArmCanonicalInteractionData

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {L : SideLength} {I V E F : Type*} [DecidableEq V] [DecidableEq E] [Fintype F] [Fintype V]

/-- At each fixed canonical bath, the physical endpoint law is recovered by
forgetting the expansion choice. Selecting a prescribed set of arms gives a
submeasure of at most the corresponding inclusion factor times that law.
The defect bound is required only for endpoint lists of nonzero weight. -/
theorem augmentedClosedMeasure_canonical_marginal_and_selection_bound
    (m : OpenArmCanonicalInteractionData L V E F) (v : Interaction)
    (ν : Measure (I → Torus L)) (pair : V → I) (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (ht : ∀ j, 0 < duration j) {allowed : Set (I → Torus L)}
    (hAllowed : MeasurableSet allowed) (Δ : ℕ) (hEnds : ∀ e ∈ m.edges, (m.ends e).card = 2)
    (hDegree : ∀ j, (m.edges.filter fun e ↦ j ∈ m.ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3) :
    let model := m.endpointModel v pair anchor incoming duration ht
    let base := m.closedEndpointBase v pair anchor incoming duration allowed
    let actual := ν.withDensity (fun u ↦ base u *
      ENNReal.ofReal (∫ a, ∏ e ∈ m.edges, openArmCanonicalPairWeight L v (m.pairTimes e).overlap
        (m.pairTimes e).phase (a (m.firstArm e).val, a (m.secondArm e).val) ∂model.sample u))
    let augmented := model.augmentedClosedMeasure ν q base
    (∀ u, base u ≠ 0 → ∀ e ∈ m.edges,
      (∫ a, m.edgeDeficit v e (fun j ↦ a j.val) ∂model.sample u) ≤ ε) →
    augmented.map Prod.snd = actual ∧ ∀ R : Finset V,
      ((augmented.restrict {p | ∀ j ∈ R, p.1 j = true}).map Prod.snd) ≤
        ENNReal.ofReal ((3 * q) ^ R.card) • actual := by
  intro model base actual augmented hMean
  have h := model.augmentedClosedMeasure_marginal_and_selection_bound ν base
    (m.measurable_closedEndpointBase v pair anchor incoming duration ht hAllowed)
    Δ hEnds hDegree hε hq hq₁ hScale hqSmall hMean
  have hActual : ν.withDensity (fun u ↦ base u * ENNReal.ofReal (model.interactionWeight u)) = actual := by
    refine congrArg (ν.withDensity) (funext fun u ↦ ?_)
    change base u * ENNReal.ofReal
      ((m.endpointModel v pair anchor incoming duration ht).interactionWeight u) = _
    rw [m.endpointModel_interactionWeight v pair anchor incoming duration ht u]
  exact ⟨h.1.trans hActual, fun R ↦ hActual ▸ h.2 R⟩

end
end BoseEinstein.OpenArmCanonicalInteractionData

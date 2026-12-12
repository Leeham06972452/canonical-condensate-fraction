import BoseEinstein.LocalExchangeInteraction
import BoseEinstein.LocalExchangeScreening
import BoseEinstein.LocalExchangeScreeningLoss

/-!
# Interaction after proximity routing

Any retained auxiliary label with a completed proximity test gives a zero
factor in the routing amplitude. This supplies the mixed-pair hypothesis of
the interaction comparison on each fixed discarded-species component.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι α κ : Type*} [Fintype α]

/-- A fixed routing component of the input species wave. The lists of
tests and their values may depend on the species assignment. -/
def localExchangeRoutedAmplitude (ψ : (ι → Bool) → ℂ)
    (testSet : (ι → Bool) → α → Finset κ) (q : (ι → Bool) → α → κ → ℝ)
    (routing : (ι → Bool) → α → Bool) (s : ι → Bool) : ℂ :=
  (exchangeScreenAssignmentAmplitude (fun a ↦ exchangeScreenAngle (testSet s a) (q s a))
    (routing s) : ℂ) * ψ s

/-- A close-pair witness from a retained label kills the routed wave. -/
theorem localExchangeRoutedAmplitude_eq_zero (ψ : (ι → Bool) → ℂ)
    (testSet : (ι → Bool) → α → Finset κ) (q : (ι → Bool) → α → κ → ℝ)
    (routing : (ι → Bool) → α → Bool) (s : ι → Bool) (a : α) (k : κ)
    (hr : routing s a = false) (hk : k ∈ testSet s a) (hq : q s a k = 1) :
    localExchangeRoutedAmplitude ψ testSet q routing s = 0 := by
  have hz := exchangeScreenAssignmentAmplitude_eq_zero
    (fun a ↦ exchangeScreenAngle (testSet s a) (q s a)) (routing s) a hr
    (exchangeScreenAngle_cos_eq_zero hk hq)
  simp [localExchangeRoutedAmplitude, hz]

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- The screened interaction bound applied directly to a routing
component. A potentially interacting mixed transition supplies a complete
test against its retained auxiliary label. -/
theorem localExchangeInteractionEnergy_routed_rotate_le (θ : ι → ℝ)
    (ψ : (ι → Bool) → ℂ) (testSet : (ι → Bool) → α → Finset κ)
    (q : (ι → Bool) → α → κ → ℝ) (routing : (ι → Bool) → α → Bool)
    (vin vout : Bool → ι → ι → ℝ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hScreen : ∀ i j, i < j → ∀ b, vout b i j ≠ 0 → ∀ s, s i ≠ s j →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) ≠ 0 →
      ∃ a k, routing s a = false ∧ k ∈ testSet s a ∧ q s a k = 1)
    (hBudget : ∀ i j, i < j → ∀ s, s i = s j → localExchangeRoutedAmplitude ψ testSet q routing s ≠ 0 →
      (∑ b, vout b i j * (localExchangeCoefficient (θ i) b (s i) *
        localExchangeCoefficient (θ j) b (s j)) ^ 2) ≤ vin (s i) i j) :
    localExchangeInteractionEnergy vout (localExchangeAmplitude θ (localExchangeRoutedAmplitude ψ testSet q routing)) ≤
      localExchangeInteractionEnergy vin (localExchangeRoutedAmplitude ψ testSet q routing) := by
  refine localExchangeInteractionEnergy_rotate_le θ _ vin vout n ?_ ?_ hBudget
  · intro s hs
    apply hNumber s
    intro hz
    exact hs (by simp [localExchangeRoutedAmplitude, hz])
  · intro i j hij b hv s hne hψ
    by_contra hz
    obtain ⟨a, k, hr, hk, hq⟩ := hScreen i j hij b hv s hne hz
    exact hψ (localExchangeRoutedAmplitude_eq_zero ψ testSet q routing s a k hr hk hq)

end
end BoseEinstein

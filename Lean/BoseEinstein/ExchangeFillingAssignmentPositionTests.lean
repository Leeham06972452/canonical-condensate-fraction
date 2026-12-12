import BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
import BoseEinstein.LocalExchangeOutputMarginalPosition

/-! Position expectations through the native tagged assignment disintegration. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped ENNReal

open private measurable_exchangeAssignmentInjection exchangeAssignment_map_le
  from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
open private exchangePositionIntegrable from BoseEinstein.LocalExchangeOutputMarginalPosition

noncomputable section

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
variable {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

set_option maxHeartbeats 1550000 in
/-- The position expectation of the actual tagged wave is the sum over its physical
assignment branches, with no additional combinatorial factor. -/
theorem exchangeFillingAssignmentIsometry_positionTest_expectation
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure μ))
    (c : (ι → Σ s, X s) → ℝ) (hc : Measurable c) {C : ℝ} (hc₀ : ∀ x, 0 ≤ c x) (hcC : ∀ x, c x ≤ C) :
    (∑ a : ι → S, ∫ x, c (exchangeAssignmentInjection a x) *
      ‖exchangeFillingAssignmentIsometry μ u a x‖ ^ 2 ∂(Measure.pi fun i ↦ μ (a i))) =
      ∫ x, c x * ‖u x‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure μ) := by
  let g (x : ι → Σ s, X s) := c x * ‖u x‖ ^ 2
  have hg : Integrable g (Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure μ) :=
    exchangePositionIntegrable u hc hc₀ hcC
  have hm (a : ι → S) :
      Integrable g ((Measure.pi fun i ↦ μ (a i)).map (exchangeAssignmentInjection a)) :=
    hg.mono_measure (exchangeAssignment_map_le μ a)
  have hMeasure := congrArg (fun ν : Measure (ι → Σ s, X s) ↦ ∫ x, g x ∂ν)
    (exchangeSpeciesSumMeasure_pi (I := ι) μ)
  change _ = ∫ x, g x ∂(Measure.pi fun _ : ι ↦ exchangeSpeciesSumMeasure μ)
  rw [hMeasure, integral_finsetSum_measure (fun a _ ↦ hm a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_map (measurable_exchangeAssignmentInjection a).aemeasurable (hm a).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [exchangeFillingAssignmentIsometry_ae μ u a] with x hx
  change c (exchangeAssignmentInjection a x) * ‖exchangeFillingAssignmentIsometry μ u a x‖ ^ 2 = _
  rw [hx]

end
end BoseEinstein

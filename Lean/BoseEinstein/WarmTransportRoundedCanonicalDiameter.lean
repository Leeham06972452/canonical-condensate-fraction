import BoseEinstein.WarmTransportRoundedDiameterCost
import BoseEinstein.WarmTransportBathDiameterMoment

/-! The physical warm diameter cost from canonical excision. -/

namespace BoseEinstein

open Filter MeasureTheory MarkedSegment
open scoped Topology

noncomputable section

/-- The actual canonical warm mean diameter loss is exponentially small
in the inverse square root of the segment multiplier on the rounded mesh. -/
theorem exists_eventually_roundedWarmDiameterCost
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) :
    ∃ (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ∀ {t₀ : ℝ}, 0 < t₀ →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmDiameterCostAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ (C * Real.exp (-c / Real.sqrt t₀)) := by
  apply exists_eventually_roundedWarmDiameterCost_of_excision _ v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
  intro b v T k hN A hA R hZ hBath B ν α
  have h := sum_canonicalTerminalLargeDiameter_measure_le_bath b v T k hN hA R hZ hBath
  dsimp only at h
  rw [lintegral_wholePeriodCenteredPinMass_eq_endpointVolume b.side T k hA R warmTransportFullRecording] at h
  exact h

end
end BoseEinstein

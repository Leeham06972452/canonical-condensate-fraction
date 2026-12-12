import BoseEinstein.CanonicalTerminalLongMarkMass

/-! # Canonical eligible terminal supply from the short-cycle activities -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The eligible terminal density is close in mean absolute error to the
bulk density minus the thermal density. The physical total-count error is
the only remaining unmarked count input. The short-cycle error uses both
partition comparisons and the distinct-cycle second moment. The buffered
band contributes its own canonical activity sum. -/
theorem integral_abs_canonicalTerminalEligibleDensity_sub_le_of_cycleActivities
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    {P Q periods : ℕ} (hPQ : P ≤ Q) (hPeriods : periods ≤ Q)
    (α : Set.Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ))
    (a q : ℕ → ℝ) {thermal : ℝ} (hThermal : 0 ≤ thermal)
    (ha : ∀ n < min b.particles P, 0 ≤ a n) (hq : ∀ n < min b.particles P, 0 ≤ q n)
    (hBath : ∀ n < min b.particles P,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hAccept : ∀ n < min b.particles P, ENNReal.ofReal (q n) ≤
      cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n))
    (hRatio : ∀ n < min b.particles P, ∀ m < min b.particles P,
      m + 1 ≤ b.particles - (n + 1) →
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1) - (m + 1))) v T /
        interactionPartitionFunction b v T ≤ a n * a m) :
    let μ := canonicalLoopMeasure b v T
    let V := (volume : Measure (Torus b.side)).real A
    let ρ := (b.particles : ℝ) / b.volume
    let total := canonicalTerminalCount b A (fun _ ↦ univ)
    let upper := ∑ n ∈ Finset.range (min b.particles P), canonicalTerminalCycleActivity b v T n
    let lower := canonicalTerminalShortLowerActivity b v T P q
    let pair := canonicalTerminalShortPairActivity b T P a
    let band := ∑ n ∈ terminalCycleBand b P Q, canonicalTerminalCycleActivity b v T n
    (∫ p, |canonicalTerminalEligibleCount b A Q periods p / ((α : ℝ) * V) - (ρ - thermal)|
        ∂canonicalMarkedLoopMeasure b v T α) ≤
      (∫ p, |total p / V - ρ| ∂μ) +
        Real.sqrt (pair ^ 2 + ((P : ℝ) / V) * upper - 2 * thermal * lower + thermal ^ 2) +
        band + Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (periods : ℝ) * (α : ℝ) * ρ := by
  intro μ V ρ total upper lower pair band
  let short := canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ P})
  have hMark := integral_abs_canonicalTerminalEligibleDensity_sub_le b v T hZ hA hVol hPeriods α hα (ρ - thermal)
  have hLong := integral_abs_canonicalTerminalLongDensity_sub_le b v T hZ hA hVol hPQ thermal
  have hShort := integral_abs_canonicalTerminalShortDensity_sub_le b v T hZ hA hVol P a q
    hThermal ha hq hBath hAccept hRatio
  exact hMark.trans (add_le_add (add_le_add (hLong.trans (add_le_add (add_le_add le_rfl hShort) le_rfl))
    le_rfl) le_rfl)

end
end BoseEinstein

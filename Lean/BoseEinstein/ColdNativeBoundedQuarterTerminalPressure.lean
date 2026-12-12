import BoseEinstein.ColdNativeBoundedQuarterOriginalFilling
import BoseEinstein.ColdNativeHealingClockCases
import BoseEinstein.SparseProbeGrowingReadout

/-! Bounded cold pressure from the original terminal filling alone. -/

namespace BoseEinstein

open Filter Set GoodSiteRouting OAI.HardSphere
open scoped Topology

noncomputable section

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a positive lower healing clock, the original selected active coarse
filling gives both the bounded quarter density and its pressure barrier. -/
theorem exists_ordered_boundedColdQuarter_pressure_of_terminalFilling
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {clockLower : ℝ} (hClockLower : 0 < clockLower)
    (hClock : ∀ᶠ i in atTop, clockLower ≤
      ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base)
    {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∃ εMax > (0 : ℝ), ∃ density > (0 : ℝ),
    ∀ {ε : ℝ}, 0 < ε → ε ≤ εMax →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
        (4 * ((coarseFactor * base : ℕ) : ℝ)) ε (2 * δ) 0) →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (fun full v τ _ μ m S ↦
        let r := torusMeshWidth full.side m
        let inner := coldProbeHalfRegion full.side S (torusMeshCenter full.side) (r / 4)
        sparseProbeQuarterActiveDensity full v τ S ε μ density ∧
        (ε * density / 64) * (S.card : ℝ) * r ≤
          -canonicalStaticFieldPressure full v τ (inner.indicator (fun _ ↦ (1 : ℝ))) (-(ε / r ^ 2))) := by
  let v := Interaction.bounded a
  let multiplier := 4 * (coarseFactor : ℝ)
  have hMultiplier : 4 ≤ multiplier := by
    have h : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hCoarseFactor
    dsimp only [multiplier]
    linarith only [h]
  have hPeriod := eventually_nativeHealingClock_ge_of_scaled hρ hClock
  obtain ⟨εMax, density, hεMax, _, hDensity, hArm⟩ :=
    exists_ordered_boundedColdQuarterActiveDensity_uniform_of_originalFilling a ρ T hρ hρ₀ hCold hBase hζ hδ
      hMultiplier (mul_pos hClockLower rescaledKineticCoefficient_pos) hPeriod
  refine ⟨εMax, hεMax, density, hDensity, ?_⟩
  intro ε hε hSmall hFill
  have hFill' : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (WarmSelectedQuarterActiveCoarseFilling multiplier (multiplier * (base : ℝ)) ε (2 * δ) 0) multiplier := by
    simpa only [EventuallyColdRoundedWitnesses, EventuallyWarmRoundedWitnesses, multiplier, Nat.cast_mul, mul_assoc] using hFill
  have hQuarter := hArm hε hSmall hFill'
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ (hρ₀.mono_right nhdsWithin_le_nhds)
    le_rfl zero_lt_one hCold
  unfold EventuallyColdRoundedWitnesses at hQuarter
  unfold EventuallyWarmRoundedWitnesses
  filter_upwards [hQuarter] with nominal hnQuarter
  filter_upwards [hnQuarter, hFree] with i hiQuarter hiFree
  filter_upwards [hiQuarter, hiFree] with box hbQuarter hbFree
  intro b v' τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i)) (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hv' : v' = .bounded a' := rfl
  have hZ : 0 < interactionPartitionFunction b v' τ := hv' ▸ boundedPartitionFunction_pos b a' τ
  have hSupport (j : Fin (b.particles + 1)) : canonicalFreeEnergy b v' τ - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v' τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hActive : sparseProbeQuarterActiveDensity b v' τ S ε μ density := hbQuarter mesh V hV hValid
  exact ⟨hActive, sparseProbeQuarter_pressureBarrier b v' τ hZ (mesh.siteCount_pos hBase) S hε.le μ density hSupport hActive⟩

end
end BoseEinstein

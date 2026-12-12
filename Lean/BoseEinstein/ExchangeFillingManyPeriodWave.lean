import BoseEinstein.ExchangeFillingTiltedBridgeWave
import BoseEinstein.LongProbeShortThermalLimit

/-!
# Retained roots from coarse filling in the many-period regime

The thermal series supplies the short-cycle subtraction in the ordered
volume and dilute limits. The surviving mean is evaluated on the same
phase-zero tilted path law as the original coarse count.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

private def exchangeFillingTemperature (β : ℝ) (hβ : 0 < β) : Temperature :=
  ⟨4 * Real.pi / β, by positivity⟩

/-- In the many-period regime the retained phase-zero count on the coarse
region is at least a fixed positive density. The short-cycle cutoff is
twice the number of periods in the chosen healing-time fraction. -/
theorem eventually_exchangeFilling_manyPeriod_retainedMean
    {ι κ : Type*} {dilute : Filter ι} {box : Filter κ}
    (b : ι → κ → Box) (v : ι → κ → Interaction) (u β : ι → ℝ) (hβpos : ∀ i, 0 < β i)
    (A D : ∀ i k, Set (Torus (b i k).side)) (s : ι → κ → ℝ)
    (j : ∀ i k, Fin ((b i k).particles + 1))
    {τ B βmin δ : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) (hβmin : 0 < βmin)
    (hδ : 0 < δ) (hβ : ∀ᶠ i in dilute, βmin ≤ β i)
    (hPos : ∀ᶠ i in dilute, 0 < u i * β i)
    (hRate : Tendsto (fun i ↦ u i * β i) dilute (𝓝 0))
    (hSide : ∀ i, Tendsto (fun k ↦ (b i k).side.val ^ 2 * (4 * Real.pi / β i)) box atTop) :
    let T (i : ι) := exchangeFillingTemperature (β i) (hβpos i)
    let μ (i : ι) := 4 * Real.pi * (B * u i)
    let thermal (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
    let P (i : ι) := 2 * ⌊τ / (u i * β i)⌋₊
    let activeBox (i : ι) (k : κ) := (b i k).withParticles (j i k)
    let ν (i : ι) (k : κ) := canonicalStaticFieldTiltedLaw (activeBox i k) (v i k) (T i)
      ((D i k).indicator 1) (-s i k)
    (∀ᶠ i in dilute, ∀ᶠ k in box,
      MeasurableSet (A i k) ∧ MeasurableSet (D i k) ∧ 0 ≤ s i k ∧
      0 < interactionPartitionFunction (b i k) (v i k) (T i) ∧
      staticFieldMaxSectorRatio (b i k) (v i k) (T i) ((D i k).indicator 1) (-s i k) (μ i) =
        staticFieldSectorRatio (b i k) (v i k) (T i) ((D i k).indicator 1) (-s i k) (μ i) (j i k) ∧
      (thermal i + δ / 2) * (volume : Measure (Torus (b i k).side)).real (A i k) ≤
        ∫ p, canonicalTerminalCount (activeBox i k) (A i k) (fun _ ↦ univ) p ∂ν i k) →
    ∀ᶠ i in dilute, ∀ᶠ k in box,
      (δ / 3) * (volume : Measure (Torus (b i k).side)).real (A i k) ≤
        ∫ p, canonicalTerminalCount (activeBox i k) (A i k)
          (fun l ↦ {σ | P i < rootedCycleLength σ l}) p ∂ν i k := by
  intro T μ thermal P activeBox ν hFill
  have hThermal := eventually_longProbe_shortThermalError_physical_successive
    (fun i k ↦ (b i k).side) u β hτ hB hβmin hβpos hβ hPos hRate hSide
    (ε := δ / 6) (by positivity)
  filter_upwards [hFill, hThermal] with i hiFill hiThermal
  filter_upwards [hiFill, hiThermal] with k hkFill hkThermal
  obtain ⟨hA, hD, hs, hZ, hActive, hCount⟩ := hkFill
  have hInv : (T i).val⁻¹ = β i / (4 * Real.pi) := inv_div _ _
  have hTilt (n : ℕ) : μ i * (n + 1 : ℕ) / (T i).val = (B * (u i * β i)) * ((n : ℝ) + 1) := by
    rw [div_eq_mul_inv, hInv]
    dsimp only [μ]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hUpper :
      (∑ n ∈ Finset.range (P i),
        (freeTorusHeatKernel (b i k).side ((n + 1 : ℕ) * (T i).val⁻¹) 0 0).toReal *
          Real.exp (μ i * (n + 1 : ℕ) / (T i).val)) ≤ thermal i + δ / 6 := by
    simp only [hTilt, hInv, P, thermal]
    simp_rw [mul_comm (freeTorusHeatKernel _ _ _ _).toReal (Real.exp _)]
    linarith only [(abs_lt.mp hkThermal).2]
  exact exchangeFilling_activeLongRootMean_lower (b i k) (v i k) (T i)
    hA hD hs (μ i) (j i k) (P i) hZ hActive hUpper hCount

end
end BoseEinstein

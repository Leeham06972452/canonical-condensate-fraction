import BoseEinstein.BelowCriticalPhysicalPathReduction
import BoseEinstein.CanonicalPhysicalRemovalSupportingLine
import BoseEinstein.PhysicalScatteringLengthPositive

/-! The two cold bridge clocks suffice on every dilute temperature sequence. -/
namespace BoseEinstein

open Filter Set
open scoped Topology ENNReal
open private scaledInverseTemperature_densityDilationTemperature from BoseEinstein.CanonicalPhysicalRemovalSupportingLine

/-- The dimensionless inverse temperature relative to the healing clock
either tends to zero or eventually stays above a positive constant. -/
def ColdHealingClockCase (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) : Prop :=
  let q (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i)
  Tendsto q atTop (𝓝 0) ∨ ∃ c > 0, ∀ᶠ i in atTop, c ≤ q i

/-- The normalized clock product is invariant under the density dilation
used to formulate the whole-period estimates. -/
theorem tendsto_dilatedHealingClock_zero_of_scaled {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature}
    (hρ : ∀ i, 0 < ρ i)
    (hZero : Tendsto (fun i ↦
      (v.densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0) := by
  simpa only [scaledInverseTemperature_densityDilationTemperature] using hZero

/-- Convert a lower bound for the normalized clock to the physical
inverse temperature in the two-cut path law. -/
theorem eventually_nativeHealingClock_ge_of_scaled {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature}
    (hρ : ∀ i, 0 < ρ i) {c : ℝ}
    (hc : ∀ᶠ i in atTop,
      c ≤ (v.densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i)) :
    ∀ᶠ i in atTop, c * rescaledKineticCoefficient ≤
      (v.densityDilation (hρ i)).scatteringLength * (densityDilationTemperature (hρ i) (T i)).val⁻¹ := by
  filter_upwards [hc] with i hi
  simpa only [densityDilationTemperature, inv_inv, mul_assoc] using
    mul_le_mul_of_nonneg_right hi rescaledKineticCoefficient_pos.le

private theorem exists_coldClockSubsequence (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (q ∘ φ) atTop (𝓝 0) ∨ ∃ c > 0, ∀ᶠ i in atTop, c ≤ q (φ i)) := by
  by_cases hLower : ∃ c > 0, ∀ᶠ i in atTop, c ≤ q i
  · exact ⟨id, strictMono_id, Or.inr hLower⟩
  · have hSmall (n : ℕ) : ∃ᶠ i in atTop, q i < 1 / ((n : ℝ) + 1) := by
      intro h
      exact hLower ⟨_, by positivity, h.mono fun _ hi ↦ le_of_not_gt hi⟩
    obtain ⟨φ, hφ, hUpper⟩ := extraction_forall_of_frequently hSmall
    have hLimit : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨φ, hφ, Or.inl (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
      (Eventually.of_forall fun n ↦ hq (φ n)) (Eventually.of_forall fun n ↦ (hUpper n).le))⟩

/-- An endpoint lower bound in each of the two bridge-clock cases
implies the ordered cold endpoint bound for any temperature sequence.
The scales and gains may depend on the chosen subsequence. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldHealingClockCases
    (hCases : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ColdHealingClockCase v ρ T hρ →
      ∀ tolerance > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - tolerance)) ≤ openCycleEndpointAverage b v (T i))
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0)) :
    ∀ tolerance > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - tolerance)) ≤ openCycleEndpointAverage b v (T i) := by
  intro tolerance ht
  let P (i : ℕ) := ∀ᶠ b in thermodynamic (ρ i),
    ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - tolerance)) ≤ openCycleEndpointAverage b v (T i)
  change ∀ᶠ i in atTop, P i
  by_contra hFail
  have hBad : ∃ᶠ i in atTop, ¬ P i := by simpa only [not_eventually] using hFail
  obtain ⟨φ, hφ, hφBad⟩ := extraction_of_frequently_atTop hBad
  let q (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength * scaledInverseTemperature (ρ i) (T i)
  have hq (i : ℕ) : 0 ≤ q i :=
    mul_nonneg (v.densityDilation (hρ i)).scatteringLength_pos.le (scaledInverseTemperature_pos (hρ i) (T i)).le
  obtain ⟨ψ, hψ, hCase⟩ := exists_coldClockSubsequence (q ∘ φ) (fun i ↦ hq (φ i))
  have hSeq := (hφ.comp hψ).tendsto_atTop
  have hP := hCases v (ρ ∘ φ ∘ ψ) (T ∘ φ ∘ ψ) (fun i ↦ hρ (φ (ψ i)))
    (hρ₀.comp hSeq) (hCold.comp hSeq) hCase tolerance ht
  obtain ⟨i, hi⟩ := hP.exists
  exact hφBad (ψ i) hi

end BoseEinstein

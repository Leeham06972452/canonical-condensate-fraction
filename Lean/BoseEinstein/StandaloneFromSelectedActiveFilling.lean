import BoseEinstein.StandaloneFromSelectedCoarseExchange
import BoseEinstein.ColdWholePeriodQuarterDensity
import BoseEinstein.SparseProbeHardSphereColdQuarterFromTerminalFilling
import BoseEinstein.ColdNativeBoundedQuarterOriginalFilling

/-! The manuscript statements follow from the ordered active-sector coarse filling. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting
open scoped Topology

/-- For each strictly below-critical temperature limit, a single ordered
active-sector filling bound supplies both manuscript statements. The selected
coarse factor and filling margin are fixed before the gain and the ordered limits. -/
theorem standaloneTheorem1_and_corollary2_of_selectedActiveFilling
    (hFilling : ∀ {base : ℕ}, 30 < base → ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → (base : ℝ) ^ ζ = 2 →
      ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ico (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      ∃ coarseFactor : ℕ, 0 < coarseFactor ∧ ∃ δ > 0, ∀ {gain : ℝ}, gain ∈ Ioc (0 : ℝ) 1 →
        EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
          (WarmSelectedQuarterActiveCoarseFilling (4 * (coarseFactor : ℝ))
            (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)))) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_selectedCoarseExchange ?_ ?_
  · intro base hBase ζ hζ hζ₁ hζb v ρ T hρ hρ₀ hCold hCase
    obtain ⟨coarseFactor, hFactor, δ, hδ, hFill⟩ :=
      hFilling hBase hζ hζ₁ hζb v ρ T hρ hρ₀ 0 ⟨le_rfl, zero_lt_one⟩ hCold
    let A := 4 * (coarseFactor : ℝ)
    have hA : 4 ≤ A := by
      have h : (1 : ℝ) ≤ coarseFactor := Nat.one_le_cast.mpr hFactor
      dsimp only [A]
      linarith only [h]
    refine ⟨A, hA, ?_⟩
    have hb₀ : 0 < base := by omega
    have hColdFill {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
        EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
          (WarmSelectedQuarterActiveCoarseFilling A
            (4 * ((coarseFactor * base : ℕ) : ℝ)) ε δ 0) := by
      simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using hFill hε
    rcases hCase with hSmall | ⟨period, hPeriod, hClock⟩
    · obtain ⟨D, hD, hExchange⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary
        v ρ T hρ hρ₀ 0 ⟨le_rfl, zero_lt_one⟩ hCold
      have hAux : EventuallyNativeCoarseExchange D v ρ T hρ :=
        fun hl hl₁ ↦ hExchange _ ⟨hl, hl₁⟩
      exact exists_eventually_coldWholePeriodQuarterActiveDensity_of_selectedFilling
        v ρ T hρ (hρ₀.mono_right nhdsWithin_le_nhds) hCold
        (tendsto_dilatedHealingClock_zero_of_scaled hρ hSmall) hFactor hb₀ hζ₁ hδ hD hAux hColdFill
    · cases v with
      | hardSphere a =>
        obtain ⟨εMax, hMax, density, hDensity, hQuarter⟩ :=
          exists_ordered_hardSphereColdQuarter_pressure_of_terminalFilling a ρ T hρ hρ₀ hCold
            hPeriod hClock hFactor hb₀ hζ₁ (half_pos hδ)
        let ε := min εMax 1
        have hε : 0 < ε := lt_min hMax one_pos
        have hFill' := hColdFill (ε := ε) ⟨hε, min_le_right _ _⟩
        rw [← show 2 * (δ / 2) = δ by ring] at hFill'
        have hPressure := hQuarter hε (min_le_left _ _) hFill'
        exact ⟨ε, hε, density, hDensity,
          EventuallyWarmRoundedWitnesses.mono hPressure (fun _ _ _ _ _ _ _ h ↦ h.1)⟩
      | bounded a =>
        obtain ⟨ε, density, hε, hε₁, hDensity, hQuarter⟩ :=
          exists_ordered_boundedColdQuarterActiveDensity_of_originalFilling a ρ T hρ hρ₀ hCold
            hb₀ hζ₁ (half_pos hδ) hA (mul_pos hPeriod rescaledKineticCoefficient_pos)
            (eventually_nativeHealingClock_ge_of_scaled hρ hClock)
        refine ⟨ε, hε, density, hDensity, hQuarter ?_⟩
        change EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
          (WarmSelectedQuarterActiveCoarseFilling A (A * (base : ℝ)) ε (2 * (δ / 2)) 0)
        have hWidth : A * (base : ℝ) = 4 * ((coarseFactor * base : ℕ) : ℝ) := by
          simp only [A, Nat.cast_mul, mul_assoc]
        rw [hWidth, show 2 * (δ / 2) = δ by ring]
        exact hColdFill ⟨hε, hε₁⟩
  · intro base hBase ζ hζ hζ₁ hζb v ρ T hρ hρ₀ θ hθ hWarm
    exact hFilling hBase hζ hζ₁ hζb v ρ T hρ hρ₀ θ ⟨hθ.1.le, hθ.2⟩ hWarm

end BoseEinstein

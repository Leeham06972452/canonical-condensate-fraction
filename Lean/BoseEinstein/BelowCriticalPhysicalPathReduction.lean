import BoseEinstein.BelowCriticalColdEndpointFromPaths
import BoseEinstein.BelowCriticalDensityUnitRectangles

/-! # Main statements from the cold path bounds and warm terminal rectangles -/

namespace BoseEinstein

open Filter Set
open scoped ENNReal Topology

/-- The warm rectangle comparison with arbitrarily small absolute loss and
trim on a chosen nominal mesh. -/
def BelowCriticalWarmRectangleBounds (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) : Prop :=
  ∃ (B : ℕ) (L : ℕ → ℝ), 1 < B ∧ Tendsto L atTop atTop ∧
    ∀ ζ > 0, ∃ w ∈ Icc (0 : ℝ) (min ζ (1 / 8)), ∃ rNom > 0,
      ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ∀ m : RoundedCondensateMesh (B : ℝ) (L i) rNom (scaledBox (hρ i) b).side.val,
          ∃ n > 0, TerminalCubeKernelLowerBound (scaledBox (hρ i) b) (v.densityDilation (hρ i))
            (densityDilationTemperature (hρ i) (T i)) m.siteCount n w
            (idealFraction 1 (densityDilationTemperature (hρ i) (T i)) - ζ)

/-- The physical endpoint at zero limiting reduced temperature and the
warm terminal rectangles imply both manuscript statements. -/
theorem standaloneTheorem1_and_corollary2_of_coldEndpoint_and_warmRectangles
    (hCold : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (_hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i))
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmRectangleBounds v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  suffices hMain : StandaloneTheorem1 from ⟨hMain, standaloneCorollary2_of_main hMain⟩
  apply standaloneTheorem1_iff_belowCriticalEndpoint.mpr
  intro v
  apply belowCriticalOpenCycleEndpointLowerEstimate_of_sequences
  intro δ hδ ε hε ρ T hρ hρ₀ hFrac θ hθ hRatio
  by_cases hZero : θ = 0
  · subst θ
    exact hCold v ρ T hρ hρ₀ hRatio ε hε
  · have hθPos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hZero)
    have hθLt : θ < 1 := by
      refine lt_of_le_of_ne hθ.2 ?_
      intro hOne
      subst θ
      have hPower := (Real.continuousAt_rpow_const 1 (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hRatio
      rw [Real.one_rpow] at hPower
      have hLimit := ((tendsto_const_nhds (x := (1 : ℝ))).sub hPower).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      rw [sub_self, max_self] at hLimit
      have hBound := le_of_tendsto_of_tendsto tendsto_const_nhds hLimit (Eventually.of_forall hFrac)
      exact hδ.not_ge hBound
    obtain ⟨B, L, hB, hL, hRect⟩ := hWarm v ρ T hρ hρ₀ θ ⟨hθPos, hθLt⟩ hRatio
    exact eventually_openCycleEndpointAverage_ge_of_densityUnitSmallLoss v ρ T hρ hρ₀ hB hL hRect ε hε

/-- The two manuscript statements follow from physical subperiod path
estimates at zero limiting reduced temperature and terminal rectangles at
positive limiting reduced temperature. -/
theorem standaloneTheorem1_and_corollary2_of_coldPaths_and_warmRectangles
    (hCold : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ (base : ℕ) (ζ a : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
        0 ≤ ζ ∧ (base : ℝ) ^ ζ = 2 ∧ 0 < a ∧ BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a)
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmRectangleBounds v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_coldEndpoint_and_warmRectangles ?_ hWarm
  intro v ρ T hρ hρ₀ hRatio
  obtain ⟨base, ζ, a, hBase, hContract, hζ, hζb, ha, hPath⟩ := hCold v ρ T hρ hρ₀ hRatio
  exact eventually_openCycleEndpointAverage_ge_of_coldPathBounds v ρ T hρ hρ₀ hRatio
    hBase hContract hζ hζb ha hPath

end BoseEinstein

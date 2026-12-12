import BoseEinstein.WarmSelectedQuarterFillingRegime

/-! Stationary auxiliary trials on the selected coarse tori. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

/-- The auxiliary input on the selected torus has limiting density one,
the sharp upper energy bound and a finite number square. -/
theorem exists_selectedQuarterAuxiliaryTrials_of_filter
    {I : Type} {l : Filter I} (index : I → ℕ × Box)
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hIndex : Tendsto index l (volumeThenDilute atTop ρ))
    (H : I → SideLength)
    (hHeight : ∀ᶠ a in l, densityDilationHealingLength v (hρ (index a).1) ≤ (H a).val)
    {βstar : ℝ} (hβstar : 0 < βstar)
    (hβ : ∀ᶠ a in l, βstar ≤
      (densityDilationTemperature (hρ (index a).1) (T (index a).1)).val⁻¹ / rescaledKineticCoefficient) :
    let w (a : I) := v.densityDilation (hρ (index a).1)
    let β (a : I) :=
      (densityDilationTemperature (hρ (index a).1) (T (index a).1)).val⁻¹ / rescaledKineticCoefficient
    let βPos (a : I) : 0 < β a :=
      div_pos (inv_pos.mpr (densityDilationTemperature (hρ (index a).1) (T (index a).1)).property)
        rescaledKineticCoefficient_pos
    ∃ S : Set I, S ∈ l ∧
      ∃ s : ∀ a : S, FockSpectralTrial (H a.val) (w a.val),
      ∃ e : S → ℝ,
        Tendsto e (comap (Subtype.val : S → I) l) (𝓝 0) ∧
        Tendsto (fun a : S ↦ (s a).meanParticles / (H a.val).val ^ 3)
          (comap (Subtype.val : S → I) l) (𝓝 1) ∧
        ∀ a : S, (s a).translationInvariantSpatialMeans ∧ Summable (s a).weightedSectorEnergy ∧
          (0 ≤ e a ∧ |(s a).meanParticles / (H a.val).val ^ 3 - 1| ≤ e a) ∧
          ((s a).rescaledFreeEnergy (βPos a.val) / (H a.val).val ^ 3 + idealContinuumLogPressure (β a.val) / β a.val) /
            (w a.val).scatteringLength ≤
              localScatteringPolynomial (zetaThreeHalves * β a.val ^ (-(3 / 2 : ℝ))) 1 + e a ∧
          Summable (fun n ↦ (s a).numberWeight n * (n : ℝ) ^ 2) := by
  intro w β βPos
  obtain ⟨hU, _, hThermal, _, hRange, _⟩ := selectedFilling_filterRegime index v ρ T hρ hρ₀ hθ hTemp hIndex
  have hLimit : Tendsto (fun a ↦ zetaThreeHalves * β a ^ (-(3 / 2 : ℝ))) l (𝓝 (θ ^ (3 / 2 : ℝ))) := by
    simpa only [β, densityDilationTemperature_physicalInverse] using hThermal
  have hThermal₁ := hLimit.eventually_lt_const (Real.rpow_lt_one hθ.1 hθ.2 (by norm_num))
  have hThermalFit : ∀ᶠ a in l, βstar ≤ β a ∧ zetaThreeHalves * β a ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    hβ.and (hThermal₁.mono fun _ ha ↦ ha.le)
  have hHeal : ∀ᶠ a in l, (w a).scatteringLength ^ (-(1 / 2 : ℝ)) ≤ (H a).val := by
    filter_upwards [hHeight] with a ha
    have hEq : (w a).scatteringLength ^ (-(1 / 2 : ℝ)) =
        densityDilationHealingLength v (hρ (index a).1) := by
      change (w a).scatteringLength ^ (-(1 / 2 : ℝ)) = (Real.sqrt (w a).scatteringLength)⁻¹
      rw [Real.rpow_neg (w a).scatteringLength_pos.le, Real.sqrt_eq_rpow]
    simpa only [hEq] using ha
  exact exists_exchangeFilling_auxiliaryTrial_selection_withNumberSquare l w H β βPos hβstar hU
    (Eventually.of_forall fun a ↦ (hRange a).le) hThermalFit hHeal

end BoseEinstein

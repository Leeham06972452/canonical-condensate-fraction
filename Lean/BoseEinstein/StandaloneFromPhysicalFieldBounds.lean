import BoseEinstein.ColdNativeShortageComposition

/-! # The manuscript statements from the physical field bounds -/

namespace BoseEinstein

open Filter Set
open scoped Topology

/-- The geometric contraction and sparse exponent can be satisfied by
one fixed routing base. -/
theorem exists_coldRoutingBase_exponent :
    ∃ (base : ℕ) (ζ : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
      0 ≤ ζ ∧ (base : ℝ) ^ ζ = 2 := by
  obtain ⟨base, hb⟩ := exists_nat_gt (max (30 : ℝ) (Real.exp 1 * 12279600))
  have h30 : (30 : ℝ) < base := (le_max_left _ _).trans_lt hb
  have hB : 0 < (base : ℝ) := by positivity
  have hLog : 0 < Real.log base := Real.log_pos (by linarith only [h30])
  refine ⟨base, Real.log 2 / Real.log base, by exact_mod_cast h30, ?_, by positivity, ?_⟩
  · have h := (le_max_right _ _).trans_lt hb
    rw [← mul_div_assoc, div_lt_iff₀ hB, one_mul]
    exact h
  · rw [Real.rpow_def_of_pos hB, mul_comm (Real.log base), div_mul_cancel₀ _ hLog.ne',
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Theorem 1 and Corollary 2 follow from the two cold field estimates on
the actual rounded meshes and the positive-temperature terminal rectangles. -/
theorem standaloneTheorem1_and_corollary2_of_coldSparsePressures_and_warmRectangles
    (hCold : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) →
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0) →
      ∃ (base : ℕ) (ζ : ℝ), 30 < base ∧ Real.exp 1 * (12279600 / (base : ℝ)) < 1 ∧
        0 ≤ ζ ∧ (base : ℝ) ^ ζ = 2 ∧ BelowCriticalColdSparsePressures v ρ T hρ base ζ)
    (hWarm : ∀ (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i),
      Tendsto ρ atTop (𝓝[>] 0) → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ) →
      BelowCriticalWarmRectangleBounds v ρ T hρ) :
    StandaloneTheorem1 ∧ StandaloneCorollary2 := by
  refine standaloneTheorem1_and_corollary2_of_coldSites_and_warmRectangles ?_ hWarm
  intro v ρ T hρ hρ₀ hT
  obtain ⟨base, ζ, hBase, hContract, hζ, hζb, hPressure⟩ := hCold v ρ T hρ hρ₀ hT
  obtain ⟨a, ha, hSites⟩ := belowCriticalColdSubperiodSiteBounds_of_sparsePressures v ρ T hρ
    (hρ₀.mono_right nhdsWithin_le_nhds) hT (by omega) hPressure
  exact ⟨base, ζ, a, hBase, hContract, hζ, hζb, ha, hSites⟩

end BoseEinstein

import BoseEinstein.SelectedQuarterFillingInput

namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness
open scoped Topology

noncomputable section

/-- Physical data for the exact finite lower exchange. -/
structure SelectedQuarterPhysicalSupport (b : Box) (v : Interaction) (T : Temperature)
    (K μ β₀ slope : ℝ) : Prop where
  beta : β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient
  healing : 1 ≤ K
  side : 2 * K ≤ b.side.val
  partition : 0 < interactionPartitionFunction b v T
  dilute_le_beta : v.scatteringLength ≤ T.val⁻¹ / rescaledKineticCoefficient
  slope_bound : |slope| ≤ 5 * v.scatteringLength
  chemical : slope + v.scatteringLength ^ 2 ≤ rescaledKineticCoefficient * μ
  support : ∀ n, 0 < interactionPartitionFunction (b.withParticles n) v T →
    rescaledKineticCoefficient * canonicalFreeEnergy b v T + slope * ((n : ℝ) - b.particles) -
      v.scatteringLength ^ 2 * |(n : ℝ) - b.particles| ≤
      rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles n) v T
  removal : ∀ j : Fin (b.particles + 1),
    canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T
  density : b.density ≤ 2

set_option maxHeartbeats 2200000 in
/-- The physical support data are uniform in the selected coarse scale. -/
theorem exists_eventually_selectedQuarterPhysicalSupport
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    ∃ β₀ > (0 : ℝ), ∀ᶠ a in volumeThenDilute atTop ρ,
      let w := v.densityDilation (hρ a.1)
      let τ := densityDilationTemperature (hρ a.1) (T a.1)
      SelectedQuarterPhysicalSupport (scaledBox (hρ a.1) a.2) w τ
        (densityDilationHealingLength v (hρ a.1)) (108 / rescaledKineticCoefficient * w.scatteringLength)
        β₀ (rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy w τ) 1) := by
  obtain ⟨β₀, hβ₀, hData⟩ := exists_eventually_nativeRoundedSupportingInputs v ρ T hρ hρ₀ hθ hTemp 2
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.1 hθ.2 hTemp
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.1 hθ.2 hTemp
  refine ⟨β₀, hβ₀, (eventually_volumeThenDilute ρ).2 ?_⟩
  filter_upwards [hData one_pos, hPart, hFree] with i hi hPart' hFree'
  obtain ⟨hβ, _, huβ, _, _, hK, _, _, hSlope, hMu, hFe⟩ := hi
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hFe, hPart', hFree', hDensity] with box hb hPartB hFreeB hDensityB
  intro w τ
  have hCancel : rescaledKineticCoefficient * (108 / rescaledKineticCoefficient * w.scatteringLength) =
      108 * w.scatteringLength := by field_simp [rescaledKineticCoefficient_pos.ne']
  refine ⟨hβ, hK, hb.1.le, (hPartB 0 (Nat.zero_le _)).2.1, huβ, hSlope, hCancel.symm ▸ hMu,
    fun n hn ↦ (hb.2 n hn).1, ?_, hDensityB.le⟩
  intro j
  have hj : j.val ≤ (scaledBox (hρ i) box).particles := Nat.le_of_lt_succ j.isLt
  have h := hFreeB ((scaledBox (hρ i) box).particles - j.val) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h

/-- The normalized bulk slope follows the physical thermal density. -/
theorem selectedQuarter_bulkSlopeLimit
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    let w (i : ℕ) := v.densityDilation (hρ i)
    let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
    let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
    let slope (i : ℕ) := rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1
    Tendsto (fun i ↦ slope i / (w i).scatteringLength -
      2 * (1 + zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
  intro w τ β slope
  obtain ⟨hThermal, hRegime⟩ := selectedFilling_thermalRegime ρ T hρ hθ hTemp
  have hRegime' :
      (∃ βlim : ℝ, 0 < βlim ∧ zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1 ∧
        Tendsto β atTop (𝓝 βlim)) ∨ Tendsto β atTop atTop := by
    rcases hRegime with ⟨βlim, hβlim, hβ⟩ | hβ
    · have hEq := tendsto_nhds_unique ((hβ.rpow_const (.inl hβlim.ne')).const_mul zetaThreeHalves) hThermal
      exact Or.inl ⟨βlim, hβlim, hEq.symm ▸ Real.rpow_lt_one hθ.1 hθ.2 (by norm_num), hβ⟩
    · exact Or.inr hβ
  exact (exchangeFilling_physicalSupportingLine_inputs v ρ hρ T hρ₀ hRegime').1

end
end BoseEinstein

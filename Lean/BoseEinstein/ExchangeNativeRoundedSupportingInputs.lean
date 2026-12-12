import BoseEinstein.ExchangeFillingPhysicalSupportingLine
import BoseEinstein.BelowCriticalColdSubperiod

/-! Supporting slopes and healing scales for the physical exchange. -/

namespace BoseEinstein

open Filter Set
open scoped Topology
open private densityDilation_scattering_data from BoseEinstein.CanonicalSupportAboveSaturation

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The exact supporting line, inverse-temperature floor, and healing
identities hold together in both subcritical regimes. The side-length
requirement belongs to the inner thermodynamic limit. -/
theorem exists_eventually_nativeRoundedSupportingInputs
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (sideFactor : ℝ) :
    ∃ βstar > (0 : ℝ), ∀ {uMax : ℝ}, 0 < uMax → ∀ᶠ i in atTop,
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let u := w.scatteringLength
      let K := densityDilationHealingLength v (hρ i)
      let β := τ.val⁻¹ / rescaledKineticCoefficient
      let slope := rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy w τ) 1
      βstar ≤ β ∧ 0 < u ∧ u ≤ β ∧ u ≤ 1 ∧ u ≤ uMax ∧ 1 ≤ K ∧ u * K ^ 2 = 1 ∧ u * K ^ 3 = K ∧
      |slope| ≤ 5 * u ∧ slope + u ^ 2 ≤ 108 * u ∧
      ∀ᶠ b in thermodynamic (ρ i),
        let B := scaledBox (hρ i) b
        sideFactor * K < B.side.val ∧
        ∀ n : ℕ, 0 < interactionPartitionFunction (B.withParticles n) w τ →
          (rescaledKineticCoefficient * canonicalFreeEnergy B w τ +
            slope * ((n : ℝ) - B.particles) - u ^ 2 * |(n : ℝ) - B.particles| ≤
          rescaledKineticCoefficient * canonicalFreeEnergy (B.withParticles n) w τ) ∧
          (n ≤ B.particles → canonicalFreeEnergy B w τ -
            (108 / rescaledKineticCoefficient * u) * ((B.particles : ℝ) - n) ≤
            canonicalFreeEnergy (B.withParticles n) w τ) := by
  let w (i : ℕ) := v.densityDilation (hρ i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let u (i : ℕ) := (w i).scatteringLength
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let slope (i : ℕ) := rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1
  let thermal (i : ℕ) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  let b₀ := θ ^ (3 / 2 : ℝ)
  have hb₀ : b₀ < 1 := Real.rpow_lt_one hθ.1 hθ.2 (by norm_num)
  have hb₀₀ : 0 ≤ b₀ := Real.rpow_nonneg hθ.1 _
  have hThermal : Tendsto thermal atTop (𝓝 b₀) :=
    (tendsto_idealDensities_of_reducedTemperature ρ T hρ hTemp).1
  have hc := rescaledKineticCoefficient_pos
  have hBeta (i : ℕ) : (τ i).val⁻¹ / rescaledKineticCoefficient = β i := by
    change ((β i * rescaledKineticCoefficient)⁻¹)⁻¹ / rescaledKineticCoefficient = β i
    rw [inv_inv, mul_div_cancel_right₀ _ hc.ne']
  have hRegime : (∃ βlim : ℝ, 0 < βlim ∧ zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1 ∧
      Tendsto β atTop (𝓝 βlim)) ∨ Tendsto β atTop atTop := by
    by_cases hθ₀ : θ = 0
    · have hNative := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ
        (by simpa only [hθ₀] using hTemp)
      have hScaled := hNative.const_mul_atTop (inv_pos.mpr hc)
      apply Or.inr
      exact hScaled.congr (fun i ↦ by rw [mul_comm, ← div_eq_mul_inv]; exact hBeta i)
    · have hθ' : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ₀)
      let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
      have hβlim : 0 < βlim := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ')
      have hβ : Tendsto β atTop (𝓝 βlim) := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ' hTemp).2
      have hLimit : zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) = b₀ :=
        tendsto_nhds_unique ((hβ.rpow_const (.inl hβlim.ne')).const_mul zetaThreeHalves) hThermal
      exact Or.inl ⟨βlim, hβlim, by rw [hLimit]; exact hb₀, hβ⟩
  obtain ⟨hSlope, hMu, hPhysical⟩ := exchangeFilling_physicalSupportingLine_inputs v ρ hρ T hρ₀ hRegime
  change Tendsto (fun i ↦ slope i / u i - 2 * (1 + thermal i)) atTop (𝓝 0) at hSlope
  have hRatio : Tendsto (fun i ↦ slope i / u i) atTop (𝓝 (2 * (1 + b₀))) := by
    have h := hSlope.add ((hThermal.const_add 1).const_mul 2)
    simpa only [zero_add, sub_add_cancel] using h
  have hS := (tendsto_order.1 hRatio).1 (-5) (by linarith only [hb₀₀])
  have hS' := (tendsto_order.1 hRatio).2 5 (by linarith only [hb₀])
  have hU := (densityDilation_scattering_data v ρ hρ hρ₀).1
  let βstar := (4 * Real.pi) / idealTemperature 1
  have hβstar : 0 < βstar := div_pos (by positivity) (idealTemperature_pos one_pos)
  have hβ : ∀ᶠ i in atTop, βstar ≤ β i := by
    filter_upwards [(tendsto_order.1 hTemp).2 1 hθ.2] with i hi
    have hDenom : 0 < idealTemperature 1 * ((T i).val / idealTemperature (ρ i)) :=
      mul_pos (idealTemperature_pos one_pos) (div_pos (T i).property (idealTemperature_pos (hρ i)))
    dsimp only [β, βstar]
    rw [scaledInverseTemperature_eq_reducedTemperature (hρ i)]
    exact div_le_div_of_nonneg_left (by positivity) hDenom
      (mul_le_of_le_one_right (idealTemperature_pos one_pos).le hi.le)
  refine ⟨βstar, hβstar, ?_⟩
  intro uMax hMax
  filter_upwards [hβ, hU.eventually_le_const (lt_min hβstar one_pos), hU.eventually_le_const hMax,
    hS, hS', hMu, hPhysical,
    (tendsto_densityDilationHealingLength v ρ hρ hρ₀).eventually_ge_atTop 1]
    with i hβi hUi hUiMax hSi hSi' hMui hPhys hKi
  intro w' τ' u' K' β' slope'
  have hu : 0 < u i := (w i).scatteringLength_pos
  have huK : u i * K i ^ 2 = 1 := by
    change u i * (Real.sqrt (u i))⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hSlope' : |slope i| ≤ 5 * u i := by
    apply (div_le_iff₀ hu).mp
    simpa only [abs_div, abs_of_pos hu] using (abs_le.mpr ⟨hSi.le, hSi'.le⟩ : |slope i / u i| ≤ 5)
  have hβFit : βstar ≤ β' := by
    change βstar ≤ (τ i).val⁻¹ / rescaledKineticCoefficient
    rwa [hBeta i]
  have huFit : u i ≤ β' := (hUi.trans (min_le_left _ _)).trans hβFit
  refine ⟨hβFit, hu, huFit, hUi.trans (min_le_right _ _), hUiMax, hKi, huK, ?_, hSlope', hMui, ?_⟩
  · change u i * K i ^ 3 = K i
    rw [pow_succ, ← mul_assoc, huK, one_mul]
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hPhys, hSide.eventually_gt_atTop (sideFactor * K i)] with b hb hSideB
  refine ⟨hSideB, fun n hn ↦ ⟨(hb n hn).1, fun hN ↦ ?_⟩⟩
  rw [div_mul_eq_mul_div]
  exact (hb n hn).2 hN

end
end BoseEinstein

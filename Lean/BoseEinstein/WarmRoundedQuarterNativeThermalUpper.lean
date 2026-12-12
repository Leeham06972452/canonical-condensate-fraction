import BoseEinstein.WarmRoundedQuarterOrderedLongSupply
import BoseEinstein.SparseProbeWarmQuarterPhysicalThermal

/-! The actual warm rounded short-cycle sum and displacement fugacity
have the needed bounds in the native consecutive limits. -/

namespace BoseEinstein

open Filter Set MeasureTheory MarkedSegment OAI.HardSphere
open scoped Topology

open private warmQuarter_scaledInverseTemperature_densityDilation from BoseEinstein.WarmQuarterPoissonNormalization

noncomputable section

/-- At positive limiting reduced temperature the period is small compared
with the square of the healing length. -/
theorem tendsto_scatteringLength_mul_scaledInverseTemperature_of_positive_reducedTemperature
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ)) :
    Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0) := by
  let β (i : ℕ) := scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))
  have hβ : Tendsto β atTop (𝓝 ((4 * Real.pi) / (idealTemperature 1 * θ))) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2.congr
      (fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm)
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using h.mul_const v.scatteringLength
  simpa only [zero_mul] using hu.mul hβ

set_option maxHeartbeats 2900000 in
/-- The same native rounded cutoff used in the long proposal removes at
most the thermal density plus the prescribed finite error. -/
theorem eventually_warmRoundedQuarterNativeShortReturn_and_fugacity_of_periodLimit
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    {θ β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hβBand : ∀ᶠ i in atTop, β₀ ≤ scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i)))
    (hRate : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {arm err : ℝ} (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hErr : 0 < err) :
    ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let native := densityDilationTemperature (hρ i) (T i)
      let u := (v.densityDilation (hρ i)).scatteringLength
      let μ := 108 / rescaledKineticCoefficient * u
      let k := sparseWholePeriodArmIndex u (scaledInverseTemperature 1 native) arm
      (∑ l ∈ Finset.range (halfPieces k),
        (freeTorusHeatKernel B.side ((l + 1 : ℕ) * native.val⁻¹) 0 0).toReal *
          Real.exp (μ * (l + 1 : ℕ) / native.val)) ≤ θ ^ (3 / 2 : ℝ) + err ∧
        μ * (halfPieces k : ℝ) / native.val ≤ 432 ∧ u * scaledInverseTemperature 1 native ≤ arm / 2 := by
  let native (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let β (i : ℕ) := scaledInverseTemperature 1 (native i)
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * u i
  have hβEq (i : ℕ) : β i = scaledInverseTemperature (ρ i) (T i) :=
    warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)
  have hβPos (i : ℕ) : 0 < β i := scaledInverseTemperature_pos one_pos (native i)
  have hPos : ∀ᶠ i in atTop, 0 < u i * β i := Eventually.of_forall fun i ↦
    mul_pos (Interaction.scatteringLength_pos _) (hβPos i)
  have hInv (i : ℕ) : (native i).val⁻¹ = β i / (4 * Real.pi) := by
    dsimp only [β]
    rw [sparseProbeWarm_scaledInverseTemperature_one]
    field_simp
  have hTilt (i : ℕ) : μ i / (native i).val = 108 * (u i * β i) := by
    simp only [μ, rescaledKineticCoefficient, div_eq_mul_inv, inv_inv, β, sparseProbeWarm_scaledInverseTemperature_one]
    ring
  have hSide (i : ℕ) : Tendsto (fun (b : Box) ↦ b.side.val ^ 2 * (4 * Real.pi / β i)) (thermodynamic 1) atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic 1)).atTop_mul_const
      (div_pos (by positivity) (hβPos i))
  have hShort := eventually_sparseProbeWarm_shortReturn_le_thermal (box := thermodynamic 1) (fun _ b ↦ b.side)
    native u β μ hArm (show 0 ≤ (108 : ℝ) by norm_num) hβ₀ (half_pos hErr) hβPos hβBand hInv hPos hRate
    (Eventually.of_forall fun i ↦ (hTilt i).le) hSide
  have hThermal := (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  simp_rw [← hβEq] at hThermal
  filter_upwards [hShort, hThermal.eventually_lt_const (show θ ^ (3 / 2 : ℝ) < θ ^ (3 / 2 : ℝ) + err / 2 by linarith only [hErr]),
    hRate.eventually_lt_const (half_pos hArm)] with i hi hTherm hSmall
  have hFugacity : μ i * (halfPieces (sparseWholePeriodArmIndex (u i) (β i) arm) : ℝ) / (native i).val ≤ 432 := by
    have hClock := (sparseWholePeriodArmClock_duration_bounds (Interaction.scatteringLength_pos _) (hβPos i) hArm hSmall.le).2
    have h := mul_le_mul_of_nonneg_left hClock (Interaction.scatteringLength_pos (v.densityDilation (hρ i))).le
    rw [mul_div_cancel₀ _ (Interaction.scatteringLength_pos (v.densityDilation (hρ i))).ne'] at h
    have hEq : μ i * (halfPieces (sparseWholePeriodArmIndex (u i) (β i) arm) : ℝ) / (native i).val =
        216 * (u i * ((halfPieces (sparseWholePeriodArmIndex (u i) (β i) arm) : ℝ) * (β i / 2))) := by
      rw [show μ i * (halfPieces (sparseWholePeriodArmIndex (u i) (β i) arm) : ℝ) / (native i).val =
        (μ i / (native i).val) * (halfPieces (sparseWholePeriodArmIndex (u i) (β i) arm) : ℝ) by ring, hTilt]
      ring
    rw [hEq]
    nlinarith only [h, hArmHi]
  have hi' := (tendsto_scaledBox (hρ i)).eventually hi
  filter_upwards [hi'] with box hb
  exact ⟨hb.trans (by linarith only [hTherm]), hFugacity, hSmall.le⟩

/-- A fixed positive limiting reduced temperature supplies the period bounds. -/
theorem eventually_warmRoundedQuarterNativeShortReturn_and_fugacity
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {arm err : ℝ} (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hErr : 0 < err) :
    ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let native := densityDilationTemperature (hρ i) (T i)
      let u := (v.densityDilation (hρ i)).scatteringLength
      let μ := 108 / rescaledKineticCoefficient * u
      let k := sparseWholePeriodArmIndex u (scaledInverseTemperature 1 native) arm
      (∑ l ∈ Finset.range (halfPieces k),
        (freeTorusHeatKernel B.side ((l + 1 : ℕ) * native.val⁻¹) 0 0).toReal *
          Real.exp (μ * (l + 1 : ℕ) / native.val)) ≤ θ ^ (3 / 2 : ℝ) + err ∧
        μ * (halfPieces k : ℝ) / native.val ≤ 432 ∧ u * scaledInverseTemperature 1 native ≤ arm / 2 := by
  let β (i : ℕ) := scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))
  let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ : Tendsto β atTop (𝓝 βlim) := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2.congr
    (fun i ↦ (warmQuarter_scaledInverseTemperature_densityDilation (hρ i) (T i)).symm)
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using h.mul_const v.scatteringLength
  exact eventually_warmRoundedQuarterNativeShortReturn_and_fugacity_of_periodLimit v ρ T hρ
    (half_pos hβlim) hWarm ((hβ.eventually_const_lt (half_lt_self hβlim)).mono fun _ h ↦ h.le)
    (by simpa only [zero_mul] using hu.mul hβ) hArm hArmHi hErr


end
end BoseEinstein

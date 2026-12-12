import BoseEinstein.CanonicalRemovalSupportingLine
import BoseEinstein.BelowCriticalTemperatureScales

/-! # Particle-removal bounds at the physical scattering scale -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem scaledInverseTemperature_densityDilationTemperature {ρ : ℝ}
    (hρ : 0 < ρ) (T : Temperature) :
    scaledInverseTemperature 1 (densityDilationTemperature hρ T) = scaledInverseTemperature ρ T := by
  rw [scaledInverseTemperature]
  change (4 * Real.pi) / (densityLength 1 ^ 2 *
    (scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹) = _
  simp only [densityLength, Real.one_rpow, one_pow, one_mul, div_inv_eq_mul, rescaledKineticCoefficient]
  rw [mul_left_comm, mul_inv_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0), mul_one]

private theorem canonicalFreeEnergy_densityDilation_mul (b : Box) (v : Interaction) (T : Temperature)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (scaledInverseTemperature ρ T * T.val) *
      (rescaledKineticCoefficient * canonicalFreeEnergy (scaledBox hρ b)
        (v.densityDilation hρ) (densityDilationTemperature hρ T)) = canonicalFreeEnergy b v T := by
  have h := canonicalSpecificFreeEnergy_densityDilation b v T hρ
  unfold canonicalSpecificFreeEnergy at h
  have hV := (scaledBox hρ b).volume_pos.ne'
  have hβ := (scaledInverseTemperature_pos hρ T).ne'
  field_simp [hV, hβ, T.property.ne'] at h
  linear_combination h

/-- A physical slope of order `T β u` suitable for downward sector comparisons. -/
def canonicalRemovalSlope (v : Interaction) (ρ : ℝ) (T : Temperature) : ℝ :=
  108 * scaledInverseTemperature ρ T * T.val * (ρ ^ (1 / 3 : ℝ) * v.scatteringLength)

set_option maxHeartbeats 1300000 in
/-- The physical canonical free energy obeys an affine bound on every
removed sector. Its density-scaled slope is of order scattering length. -/
theorem eventually_canonicalFreeEnergy_sub_densityDilation {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in F, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) F (𝓝 b₀))
    (hb₀ : b₀ < 1) :
    ∀ᶠ i in F, ∀ᶠ b in thermodynamic (ρ i), ∀ k ≤ b.particles,
      canonicalFreeEnergy b v (T i) - canonicalRemovalSlope v (ρ i) (T i) * k ≤
        canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T i) := by
  let w (i : ι) := v.densityDilation (hρ i)
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let u (i : ι) := (w i).scatteringLength
  let c := rescaledKineticCoefficient
  let R := confinementRange v / v.scatteringLength
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hUeq (i : ι) : u i = (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength := v.scatteringLength_densityDilation (hρ i)
  have hu : Tendsto u F (𝓝 0) := by
    rw [show u = fun i ↦ (ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength from funext hUeq]
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hPos (i : ι) : 0 < u i := (w i).scatteringLength_pos
  have hβPos (i : ι) : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  have hRange : ∀ᶠ i in F, confinementRange (w i) ≤ R * u i := Eventually.of_forall fun i ↦ by
    change confinementRange (v.densityDilation (hρ i)) ≤ R * (v.densityDilation (hρ i)).scatteringLength
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    dsimp only [R]
    exact le_of_eq (by field_simp [v.scatteringLength_pos.ne'])
  have hUpper (d : ℝ) (hd : d ∈ Icc (1 : ℝ) 2) : ∀ᶠ i in F,
      canonicalBulkFreeEnergy (w i) (τ i) d + canonicalIdealPressure (τ i) ≤ 9 * u i / c := by
    have h := eventually_trialUpper_canonicalBulkFreeEnergy_le w β (fun _ ↦ d) hβPos hβ₀ hβ
      hu (Eventually.of_forall hPos) hRange hb tendsto_const_nhds (zero_lt_one.trans_le hd.1)
      (half_pos (sub_pos.mpr hb₀)) (show (1 - b₀) / 2 ≤ d - b₀ by linarith only [hd.1, hb₀]) zero_lt_one
    filter_upwards [h] with i hi
    change (c * canonicalBulkFreeEnergy (w i) (τ i) d + idealContinuumLogPressure (β i) / β i) /
      u i ≤ localScatteringPolynomial (zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) d + 1 at hi
    have hPoly : localScatteringPolynomial (zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) d ≤ 8 := by
      unfold localScatteringPolynomial
      have hSq := pow_le_pow_left₀ (zero_le_one.trans hd.1) hd.2 2
      linarith only [hSq, sq_nonneg (d - zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ)))]
    have hCap := (add_le_add hPoly (le_refl (1 : ℝ))).trans (show 8 + 1 ≤ (9 : ℝ) by norm_num)
    have hBound := (div_le_iff₀ (hPos i)).1 (hi.trans hCap)
    apply (le_div_iff₀ hc).2
    rw [add_mul, mul_comm (canonicalBulkFreeEnergy (w i) (τ i) d) c]
    have hPressure : canonicalIdealPressure (τ i) * c = idealContinuumLogPressure (β i) / β i := by
      unfold canonicalIdealPressure
      rw [scaledInverseTemperature_densityDilationTemperature]
      change ((β i * c)⁻¹ * idealContinuumLogPressure (β i)) * c = _
      field_simp [(hβPos i).ne', hc.ne']
    rwa [hPressure]
  have hPack := eventually_canonicalPacking_of_scatteringRange w (D := 3) hu hRange
  filter_upwards [hUpper 1 (by norm_num), hUpper 2 (by norm_num), hPack] with i hOne hTwo hPacking
  have hEvents := eventually_canonicalFreeEnergy_sub_of_bulkUpper (w i) (τ i) hPacking
    (div_pos (mul_pos (by norm_num) (hPos i)) hc) hOne hTwo
  filter_upwards [(tendsto_scaledBox (hρ i)).eventually hEvents] with b hb k hk
  have hAt := hb k hk
  change canonicalFreeEnergy (scaledBox (hρ i) b) (w i) (τ i) - (12 * (9 * u i / c)) * k ≤
    canonicalFreeEnergy (scaledBox (hρ i) (b.withParticles (b.particles - k))) (w i) (τ i) at hAt
  have hFactor : 0 < β i * (T i).val := mul_pos (hβPos i) (T i).property
  have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAt hc.le) hFactor.le
  rw [mul_sub, mul_sub, canonicalFreeEnergy_densityDilation_mul, canonicalFreeEnergy_densityDilation_mul] at hMul
  have hSlope : (β i * (T i).val) * (c * (12 * (9 * u i / c) * (k : ℝ))) =
      canonicalRemovalSlope v (ρ i) (T i) * (k : ℝ) := by
    rw [hUeq, canonicalRemovalSlope]
    change _ = 108 * β i * (T i).val * _ * _
    field_simp [hc.ne']
    ring
  rwa [hSlope] at hMul

/-- The removal bound holds for every limiting reduced temperature in `[0,1)`. -/
theorem eventually_canonicalFreeEnergy_sub_of_reducedTemperature {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    ∀ᶠ i in F, ∀ᶠ b in thermodynamic (ρ i), ∀ k ≤ b.particles,
      canonicalFreeEnergy b v (T i) - canonicalRemovalSlope v (ρ i) (T i) * k ≤
        canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T i) := by
  have hTc := idealTemperature_pos (show 0 < (1 : ℝ) from zero_lt_one)
  have h4π : 0 < 4 * Real.pi := by positivity
  have hβ₀ : 0 < (4 * Real.pi) / idealTemperature 1 := div_pos h4π hTc
  have hβ : ∀ᶠ i in F, (4 * Real.pi) / idealTemperature 1 ≤ scaledInverseTemperature (ρ i) (T i) := by
    filter_upwards [(tendsto_order.1 hRatio).2 1 hθ₁] with i hi
    rw [scaledInverseTemperature_eq_reducedTemperature (hρ i)]
    exact div_le_div_of_nonneg_left h4π.le
      (mul_pos hTc (div_pos (T i).property (idealTemperature_pos (hρ i))))
      (mul_le_of_le_one_right hTc.le hi.le)
  have hPow : θ ^ (3 / 2 : ℝ) < 1 := by
    exact (Real.rpow_lt_rpow hθ hθ₁ (by norm_num : 0 < (3 / 2 : ℝ))).trans_eq (Real.one_rpow _)
  exact eventually_canonicalFreeEnergy_sub_densityDilation v ρ T hρ hρ₀ hβ₀ hβ
    (tendsto_idealDensities_of_reducedTemperature ρ T hρ hRatio).1 hPow

/-- At positive limiting reduced temperature the removal slope vanishes
in units of the original temperature. -/
theorem tendsto_inv_temperature_mul_canonicalRemovalSlope {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    Tendsto (fun i ↦ (T i).val⁻¹ * canonicalRemovalSlope v (ρ i) (T i)) F (𝓝 0) := by
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hRatio).2
  have hU := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
  simp only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hU
  have h := (hβ.const_mul (108 : ℝ)).mul (hU.mul_const v.scatteringLength)
  rw [zero_mul, mul_zero] at h
  apply h.congr
  intro i
  unfold canonicalRemovalSlope
  field_simp [(T i).property.ne']
  simp only [Function.comp_apply, mul_right_comm]

/-- The removal comparison in the native energy units of a scaled box. -/
theorem eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    ∀ᶠ i in F, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ k ≤ B.particles,
        canonicalFreeEnergy B w τ - (108 / rescaledKineticCoefficient * w.scatteringLength) * k ≤
          canonicalFreeEnergy (B.withParticles (B.particles - k)) w τ := by
  filter_upwards [eventually_canonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ hθ₁ hRatio]
    with i hi
  filter_upwards [hi] with b hb
  intro B w τ k hk
  let c := rescaledKineticCoefficient
  let a := scaledInverseTemperature (ρ i) (T i) * (T i).val
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have ha : 0 < a := mul_pos (scaledInverseTemperature_pos (hρ i) (T i)) (T i).property
  apply (mul_le_mul_iff_right₀ hc).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_sub, mul_sub]
  change a * (c * canonicalFreeEnergy (scaledBox (hρ i) b) w τ) -
      a * (c * (108 / c * w.scatteringLength * (k : ℝ))) ≤
    a * (c * canonicalFreeEnergy (scaledBox (hρ i) (b.withParticles (b.particles - k))) w τ)
  rw [canonicalFreeEnergy_densityDilation_mul, canonicalFreeEnergy_densityDilation_mul]
  have hSlope : a * (c * (108 / c * w.scatteringLength * (k : ℝ))) =
      canonicalRemovalSlope v (ρ i) (T i) * k := by
    change a * (c * (108 / c * (v.densityDilation (hρ i)).scatteringLength * (k : ℝ))) = _
    rw [v.scatteringLength_densityDilation (hρ i), canonicalRemovalSlope]
    dsimp only [a]
    field_simp [hc.ne']
  rw [hSlope]
  exact hb k hk

end
end BoseEinstein

import BoseEinstein.CanonicalSupportAboveSaturation
import BoseEinstein.CanonicalPhysicalSharpSlope

/-! Physical supporting slopes for the active input and the exchange outputs. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

open private tendsto_coldIdealDensity from BoseEinstein.CanonicalPhysicalColdLocalLimit
open private densityDilation_scattering_data from BoseEinstein.CanonicalSupportAboveSaturation

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The finite-box supporting line in physical units applies to every
occupied output sector. The same line guarantees one-sided removal support
with the larger slope used to define the active input sector. -/
theorem exchangeFilling_physicalSupportingLine_inputs
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    (hTemp :
      (∃ βlim : ℝ, 0 < βlim ∧ zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) < 1 ∧
        Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 βlim)) ∨
      Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
    let u (i : ι) := (w i).scatteringLength
    let thermal (i : ι) := zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))
    let s (i : ι) := rescaledKineticCoefficient * deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1
    let μ (i : ι) := 108 * u i
    Tendsto (fun i ↦ s i / u i - 2 * (1 + thermal i)) l (𝓝 0) ∧
    (∀ᶠ i in l, s i + u i ^ 2 ≤ μ i) ∧
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i), ∀ n : ℕ,
      let B := scaledBox (hρ i) b
      0 < interactionPartitionFunction (B.withParticles n) (w i) (τ i) →
      (rescaledKineticCoefficient * canonicalFreeEnergy B (w i) (τ i) +
          s i * ((n : ℝ) - B.particles) - u i ^ 2 * |(n : ℝ) - B.particles| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy (B.withParticles n) (w i) (τ i)) ∧
      (n ≤ B.particles →
        canonicalFreeEnergy B (w i) (τ i) - (μ i / rescaledKineticCoefficient) * ((B.particles : ℝ) - n) ≤
          canonicalFreeEnergy (B.withParticles n) (w i) (τ i)) := by
  intro w τ u thermal s μ
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have hU : Tendsto u l (𝓝 0) := (densityDilation_scattering_data v ρ hρ hρ₀).1
  have hExists : ∃ βstar b₀ : ℝ, 0 < βstar ∧ b₀ < 1 ∧
      (∀ᶠ i in l, βstar ≤ β i) ∧ Tendsto thermal l (𝓝 b₀) ∧
      Tendsto (fun i ↦ s i / u i) l (𝓝 (2 * (1 + b₀))) := by
    rcases hTemp with ⟨βlim, hβlim, hBelow, hWarm⟩ | hCold
    · refine ⟨βlim / 2, zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)), half_pos hβlim,
        hBelow, (hWarm.eventually_const_lt (half_lt_self hβlim)).mono fun _ h ↦ h.le, ?_, ?_⟩
      · exact ((hWarm.rpow_const (.inl hβlim.ne')).const_mul zetaThreeHalves)
      · have h := tendsto_scaled_densityDilation_canonicalBulkFreeEnergy_deriv_warm v ρ hρ T hρ₀
          hβlim hWarm hBelow
        simpa only [s, u, w, τ, v.scatteringLength_densityDilation] using h
    · refine ⟨1, 0, zero_lt_one, zero_lt_one, hCold.eventually_ge_atTop 1,
        tendsto_coldIdealDensity hCold, ?_⟩
      have h := tendsto_scaled_densityDilation_canonicalBulkFreeEnergy_deriv_cold v ρ hρ T hρ₀ hCold
      simpa only [s, u, w, τ, v.scatteringLength_densityDilation, add_zero, mul_one] using h
  obtain ⟨βstar, b₀, hβstar, hb₀, hβ, hb, hs⟩ := hExists
  have hc := rescaledKineticCoefficient_pos
  have hSlope : Tendsto (fun i ↦ s i / u i - 2 * (1 + thermal i)) l (𝓝 0) := by
    simpa only [sub_self] using hs.sub ((hb.const_add 1).const_mul 2)
  have hMu : ∀ᶠ i in l, s i + u i ^ 2 ≤ μ i := by
    have hLimit := hs.add hU
    have hLT : 2 * (1 + b₀) + 0 < 108 := by linarith only [hb₀]
    filter_upwards [hLimit.eventually_lt_const hLT] with i hi
    have hui : 0 < u i := (w i).scatteringLength_pos
    have hMul := mul_le_mul_of_nonneg_right hi.le hui.le
    change (s i / u i + u i) * u i ≤ μ i at hMul
    rw [add_mul, div_mul_cancel₀ _ hui.ne', ← pow_two] at hMul
    exact hMul
  refine ⟨hSlope, hMu, ?_⟩
  let ε (i : ι) := u i ^ 2 / rescaledKineticCoefficient
  have hε : ∀ᶠ i in l, 0 < ε i := Eventually.of_forall fun i ↦
    div_pos (sq_pos_of_pos (w i).scatteringLength_pos) hc
  have hSupport := eventually_densityDilation_canonicalSupportingLine_across_saturation
    v ρ hρ T hρ₀ hβstar hβ hb ε hε
  filter_upwards [hSupport, hMu] with i hi hμ
  filter_upwards [(tendsto_scaledBox (hρ i)).eventually hi] with b hb' n
  intro B hn
  have hNative := hb' n
  change ((canonicalFreeEnergy B (w i) (τ i) + deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1 *
      ((n : ℝ) - B.particles) - ε i * |(n : ℝ) - B.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (B.withParticles n) (w i) (τ i) at hNative
  rw [canonicalFreeEnergyEReal, ite_eq_left hn, EReal.coe_le_coe_iff] at hNative
  have hPhysical :
      rescaledKineticCoefficient * canonicalFreeEnergy B (w i) (τ i) +
          s i * ((n : ℝ) - B.particles) - u i ^ 2 * |(n : ℝ) - B.particles| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy (B.withParticles n) (w i) (τ i) := by
    have hScaled := mul_le_mul_of_nonneg_left hNative hc.le
    convert hScaled using 1
    dsimp only [s, ε]
    field_simp [hc.ne']
  refine ⟨hPhysical, fun hN ↦ ?_⟩
  have hn' : (n : ℝ) ≤ B.particles := Nat.cast_le.mpr hN
  have hPenalty := mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hn')
  rw [abs_of_nonpos (sub_nonpos.mpr hn')] at hPhysical
  apply (mul_le_mul_iff_right₀ hc).mp
  have hCancel : rescaledKineticCoefficient * (μ i / rescaledKineticCoefficient) = μ i := by
    field_simp [hc.ne']
  rw [mul_sub, ← mul_assoc, hCancel]
  nlinarith only [hPhysical, hPenalty]

end
end BoseEinstein

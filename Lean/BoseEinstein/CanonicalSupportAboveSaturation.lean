import BoseEinstein.CanonicalHighDensitySupportingLine
import BoseEinstein.CanonicalVacuumSupportingLine

/-!
# Physical canonical supporting lines across saturation

A packed comparison density above the ideal saturation density controls
the tangent at density one. The tangent slope may be negative. Convexity
bounds the tangent at the comparison density by the sharp trial upper bound.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology
open private trialUpper_canonicalIdealPressure_eq from BoseEinstein.TrialUpperCritical

noncomputable section

private theorem densityDilation_scattering_data {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0)) :
    let w (i : ι) := v.densityDilation (hρ i)
    let u (i : ι) := (w i).scatteringLength
    Tendsto u l (𝓝 0) ∧
      ∀ i, confinementRange (w i) ≤ (confinementRange v / v.scatteringLength) * u i := by
  intro w u
  refine ⟨?_, ?_⟩
  · have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply,
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using hPow.mul_const v.scatteringLength
  · intro i
    change confinementRange (v.densityDilation (hρ i)) ≤ (confinementRange v / v.scatteringLength) *
      (v.densityDilation (hρ i)).scatteringLength
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    exact le_of_eq (by field_simp [v.scatteringLength_pos.ne'])

/-- In the units of the density dilation, the excess over the massless
pressure is bounded by a fixed multiple of the scattering length at any
fixed comparison density above the limiting ideal saturation density. -/
theorem exists_eventually_densityDilation_bulk_add_idealPressure_le_at_density
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ b₀ y : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (hy : 0 < y) (hby : b₀ < y) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
    let u (i : ι) := (w i).scatteringLength
    ∃ K > 0, ∀ᶠ i in l,
      canonicalBulkFreeEnergy (w i) (τ i) y + canonicalIdealPressure (τ i) ≤ K * u i := by
  intro w τ u
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let b (i : ι) := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hβpos (i : ι) : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  have hu (i : ι) : 0 < u i := (w i).scatteringLength_pos
  obtain ⟨hu₀, hRange⟩ := densityDilation_scattering_data v ρ hρ hρ₀
  have hTrial := eventually_trialUpper_canonicalBulkFreeEnergy_le w β (fun _ ↦ y) hβpos hβ₀ hβ
    hu₀ (Eventually.of_forall hu) (Eventually.of_forall hRange) hb tendsto_const_nhds hy
    (half_pos (sub_pos.mpr hby)) (half_le_self (sub_nonneg.mpr hby.le)) zero_lt_one
  let K := (|localScatteringPolynomial b₀ y| + 3) / c
  have hPoly : Tendsto (fun i ↦ localScatteringPolynomial (b i) y) l (𝓝 (localScatteringPolynomial b₀ y)) := by
    unfold localScatteringPolynomial
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub hb).pow 2)
  have hPolyBound := (tendsto_order.1 hPoly).2 (|localScatteringPolynomial b₀ y| + 1)
    ((le_abs_self _).trans_lt (lt_add_one _))
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [hTrial, hPolyBound] with i hi hip
  have hIdeal : c * canonicalIdealPressure (τ i) = idealContinuumLogPressure (β i) / β i := by
    have h : canonicalIdealPressure (τ i) = (idealContinuumLogPressure (β i) / β i) / c :=
      trialUpper_canonicalIdealPressure_eq (hβpos i)
    rw [h, mul_comm, div_mul_cancel₀ _ hc.ne']
  change (c * canonicalBulkFreeEnergy (w i) (τ i) y + idealContinuumLogPressure (β i) / β i) / u i ≤
    localScatteringPolynomial (b i) y + 1 at hi
  rw [← hIdeal, ← mul_add] at hi
  apply (mul_le_mul_iff_right₀ hc).1
  calc
    c * (canonicalBulkFreeEnergy (w i) (τ i) y + canonicalIdealPressure (τ i)) ≤
        (localScatteringPolynomial (b i) y + 1) * u i := (div_le_iff₀ (hu i)).1 hi
    _ ≤ (|localScatteringPolynomial b₀ y| + 3) * u i :=
      mul_le_mul_of_nonneg_right (by linarith only [hip]) (hu i).le
    _ = c * (K * u i) := by unfold K; field_simp [hc.ne']

/-- The physical canonical sectors in density-one units obey a global
supporting line at the actual bulk derivative, including at and above
saturation. The comparison density is chosen strictly above one and the
limiting ideal saturation density. -/
theorem eventually_densityDilation_canonicalSupportingLine_across_saturation
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 b₀))
    (ε : ι → ℝ) (hε : ∀ᶠ i in l, 0 < ε i) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      ((canonicalFreeEnergy b (w i) (τ i) + deriv (canonicalBulkFreeEnergy (w i) (τ i)) 1 *
        ((j : ℝ) - b.particles) - ε i * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) (w i) (τ i) := by
  intro w τ
  let y := max 1 b₀ + 1
  have hy : 1 < y := (le_max_left 1 b₀).trans_lt (lt_add_one _)
  have hby : b₀ < y := (le_max_right 1 b₀).trans_lt (lt_add_one _)
  obtain ⟨K, hK, hUpper⟩ := exists_eventually_densityDilation_bulk_add_idealPressure_le_at_density
    v ρ hρ T hρ₀ hβ₀ hβ hb (zero_lt_one.trans hy) hby
  let q := K / (y - 1)
  have hGap : 0 < y - 1 := sub_pos.mpr hy
  have hq : 0 < q := div_pos hK hGap
  obtain ⟨C, _, hAffine⟩ := exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_densityDilation
    v ρ hρ T hρ₀ hβ₀ hβ (q + 1)
  let D := max (y + 1) (C + K + 1)
  have hyD : y < D := (lt_add_one y).trans_le (le_max_left _ _)
  have hD : 1 < D := hy.trans hyD
  have hCeil : C + K + 1 ≤ D := le_max_right _ _
  obtain ⟨hu₀, hRange⟩ := densityDilation_scattering_data v ρ hρ hρ₀
  have hPack := eventually_canonicalPacking_of_scatteringRange (D := D + 1) w hu₀
    (Eventually.of_forall hRange)
  filter_upwards [hPack, hUpper, hAffine, hε] with i hp hUp hAff hεi
  let u := (w i).scatteringLength
  have hu : 0 < u := (w i).scatteringLength_pos
  let f := canonicalBulkFreeEnergy (w i) (τ i)
  let P := canonicalIdealPressure (τ i)
  let s := deriv f 1
  let a := (q + 1) * u
  let c := C * u + P
  have hDD : D < D + 1 := lt_add_one D
  have hOne : (1 : ℝ) ∈ Ioo 0 (D + 1) := ⟨zero_lt_one, hD.trans hDD⟩
  have hY : y ∈ Ioo 0 (D + 1) := ⟨zero_lt_one.trans hy, hyD.trans hDD⟩
  obtain ⟨hOpen, hLimits⟩ := canonicalPacking_bulk_limits (w i) (τ i) hp
  have hAtOne := (hLimits 1 hOne).2
  have hSecant := hOpen.deriv_le_slope hOne hY hy hAtOne.1.differentiableAt
  change s ≤ slope f 1 y at hSecant
  rw [slope_def_field, le_div_iff₀ hGap] at hSecant
  have hNonneg : 0 ≤ f 1 + P := canonicalBulkFreeEnergy_add_idealPressure_nonneg (w i) (τ i) hp hOne
  change f y + P ≤ K * u at hUp
  have hSlope : s ≤ q * u := by
    have h : s * (y - 1) ≤ K * u := by linarith only [hSecant, hNonneg, hUp]
    exact ((le_div_iff₀ hGap).2 h).trans_eq (by dsimp only [q]; ring)
  have hSlopeA : s ≤ a := hSlope.trans (by dsimp only [a]; linarith only [hu])
  have hCeiling : f 1 < (a - s) * D + s - c := by
    have hTangent : f 1 + P + s * (y - 1) ≤ K * u := by linarith only [hSecant, hUp]
    have hFar : s * (D - y) ≤ q * u * (D - y) :=
      mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr hyD.le)
    have hMargin : (C + K + 1) * u ≤ D * u := mul_le_mul_of_nonneg_right hCeil hu.le
    have hGain : 0 ≤ q * u * y := mul_nonneg (mul_nonneg hq.le hu.le) hY.1.le
    dsimp only [a, c]
    linarith only [hTangent, hFar, hMargin, hGain, hu]
  obtain ⟨hConvex, hLim⟩ := canonicalPacking_bulk_limits_on_Icc (w i) (τ i) hp
    (zero_lt_one.trans hD) hDD
  have hLarge : ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, D < (b.withParticles j).density →
      0 < interactionPartitionFunction (b.withParticles j) (w i) (τ i) →
      a * (b.withParticles j).density - c ≤ canonicalFreeEnergy (b.withParticles j) (w i) (τ i) / b.volume := by
    filter_upwards [hAff] with b hb j _ hj
    have hLower := hb j hj
    change _ ≤ canonicalFreeEnergy (b.withParticles j) (w i) (τ i) / b.volume + P at hLower
    dsimp only [a, c]
    linarith only [hLower]
  refine (eventually_globalSupportingLine_of_thermodynamic
    (allowed := fun b ↦ 0 < interactionPartitionFunction b (w i) (τ i))
    hD.le hεi hConvex hAtOne.1 hLim hAtOne.2 hSlopeA hCeiling hLarge).mono fun b hb j ↦ ?_
  exact canonicalFreeEnergyEReal_ge_of_pos_partition (w i) (τ i) (hb j)

end
end BoseEinstein

import BoseEinstein.CanonicalDensityDilationGeneral
import BoseEinstein.CanonicalHighDensitySupportingLine
import BoseEinstein.CanonicalVacuumSupportingLine

/-! # Global canonical support at the bulk chemical potential -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- A common density ceiling suffices for a dilute family. Below that ceiling,
packed convexity and the adjacent limits give the supporting line. The affine
lower bound relative to the ideal pressure controls all higher sectors. -/
theorem eventually_canonicalSharpSupportingLine_of_scaled_bounds
    {ι : Type*} {l : Filter ι} (v : ι → Interaction) (T : ι → Temperature)
    (u ε : ι → ℝ) {K : ℝ}
    (hu : ∀ᶠ i in l, 0 < u i) (hε : ∀ᶠ i in l, 0 < ε i)
    (hPacking : ∀ D > (1 : ℝ), ∀ᶠ i in l, CanonicalPacking (v i) D)
    (hBulk : ∀ᶠ i in l,
      canonicalBulkFreeEnergy (v i) (T i) 1 + canonicalIdealPressure (T i) ≤ K * u i ∧
      deriv (canonicalBulkFreeEnergy (v i) (T i)) 1 ≤ K * u i)
    (hAffine : ∃ C : ℝ, ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      0 < interactionPartitionFunction (b.withParticles j) (v i) (T i) →
      ((K + 1) * (b.withParticles j).density - C) * u i ≤
        canonicalSpecificFreeEnergy (b.withParticles j) (v i) (T i) + canonicalIdealPressure (T i)) :
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      ((canonicalFreeEnergy b (v i) (T i) + deriv (canonicalBulkFreeEnergy (v i) (T i)) 1 *
        ((j : ℝ) - b.particles) - ε i * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) (v i) (T i) := by
  obtain ⟨C, hAffine⟩ := hAffine
  let D := max 2 (C + 1)
  have hD : 1 < D := (one_lt_two (α := ℝ)).trans_le (le_max_left _ _)
  have hD' : D < D + 1 := lt_add_one _
  filter_upwards [hu, hε, hPacking (D + 1) (hD.trans hD'), hBulk, hAffine]
    with i hui hεi hPack hi hAff
  let f := canonicalBulkFreeEnergy (v i) (T i)
  let s := deriv f 1
  let P := canonicalIdealPressure (T i)
  let a := (K + 1) * u i
  let c := C * u i + P
  obtain ⟨hConvex, hLimits⟩ := canonicalPacking_bulk_limits_on_Icc (v i) (T i) hPack
    (zero_lt_one.trans hD) hD'
  have hAtOne := ((canonicalPacking_bulk_limits (v i) (T i) hPack).2 1
    ⟨zero_lt_one, hD.trans hD'⟩).2
  have hSlope : u i ≤ a - s := by
    have hDerivative : s ≤ K * u i := hi.2
    dsimp only [a]
    linarith only [hDerivative]
  have hCeiling : f 1 < (a - s) * D + s - c := by
    have hSlopeGain := mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr hD.le)
    have hInterceptGain := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (C + 1)) hui.le
    have hRef : f 1 + P ≤ K * u i := hi.1
    dsimp only [a, c] at hSlopeGain ⊢
    change (C + 1) * u i ≤ D * u i at hInterceptGain
    linarith only [hSlopeGain, hInterceptGain, hRef, hui]
  have hLarge : ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, D < (b.withParticles j).density →
      0 < interactionPartitionFunction (b.withParticles j) (v i) (T i) →
      a * (b.withParticles j).density - c ≤ canonicalFreeEnergy (b.withParticles j) (v i) (T i) / b.volume := by
    filter_upwards [hAff] with b hb j _ hj
    have hLower := hb j hj
    change _ ≤ canonicalFreeEnergy (b.withParticles j) (v i) (T i) / b.volume + P at hLower
    dsimp only [a, c]
    linarith only [hLower]
  refine (eventually_globalSupportingLine_of_thermodynamic
    (allowed := fun b ↦ 0 < interactionPartitionFunction b (v i) (T i))
    hD.le hεi hConvex hAtOne.1 hLimits hAtOne.2 ?_ hCeiling hLarge).mono fun b hb j ↦ ?_
  · linarith only [hSlope, hui]
  · exact canonicalFreeEnergyEReal_ge_of_pos_partition (v i) (T i) (hb j)

/-- Dilution eventually permits every fixed packing ceiling in density-one units. -/
theorem eventually_canonicalPacking_densityDilation
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0)) (D : ℝ) :
    ∀ᶠ i in l, CanonicalPacking (v.densityDilation (hρ i)) D := by
  have hSmall (A : ℝ) : ∀ᶠ i in l, A * (ρ i * D) ≤ 1 := by
    have h := (hρ₀.mul_const D).const_mul A
    simp only [zero_mul, mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ hi ↦ hi.le
  cases v with
  | bounded w =>
    let r := w.range + 1
    filter_upwards [hSmall (54 * r ^ 3)] with i hi
    exact (canonicalPacking_densityDilation (hρ i)).2 ⟨r, lt_add_one _, hi⟩
  | hardSphere a =>
    filter_upwards [hSmall (8 * (20 * a.val) ^ 3)] with i hi
    apply (canonicalPacking_densityDilation (hρ i)).2
    change 8 * (ρ i * D) * (20 * a.val) ^ 3 ≤ 1
    rwa [mul_right_comm]

private theorem canonicalFreeEnergy_scaledBox (b : Box) (v : Interaction) (T : Temperature)
    {ρ : ℝ} (hρ : 0 < ρ) :
    canonicalFreeEnergy (scaledBox hρ b) (v.densityDilation hρ) (densityDilationTemperature hρ T) =
      (canonicalKineticDilationAmplitude (densityDilationScale hρ)).val * canonicalFreeEnergy b v T := by
  let A := canonicalKineticDilationAmplitude (densityDilationScale hρ)
  have hT : densityDilationTemperature hρ T = ⟨A.val * T.val, mul_pos A.property T.property⟩ :=
    Subtype.ext (densityDilationTemperature_val hρ T)
  rw [← canonicalDilationBox_density b hρ, hT]
  exact canonicalFreeEnergy_canonicalDilation b v T (densityDilationScale hρ)

/-- Dilation carries the extended supporting line to physical free energies
and to the bulk derivative at the physical density. -/
theorem eventually_canonicalSharpSupportingLine_of_dilated_support
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (ε : ι → ℝ)
    (hSupport : ∀ᶠ i in l, ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ((canonicalFreeEnergy b w τ + deriv (canonicalBulkFreeEnergy w τ) 1 *
        ((j : ℝ) - b.particles) - ε i * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) w τ) :
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i), ∀ j : ℕ,
      let A := canonicalKineticDilationAmplitude (densityDilationScale (hρ i))
      ((canonicalFreeEnergy b v (T i) + deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) *
        ((j : ℝ) - b.particles) - (ε i / A.val) * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) v (T i) := by
  filter_upwards [hSupport, eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ 2]
    with i hSi hPack
  let w := v.densityDilation (hρ i)
  let τ := densityDilationTemperature (hρ i) (T i)
  let A := canonicalKineticDilationAmplitude (densityDilationScale (hρ i))
  have hDeriv : deriv (canonicalBulkFreeEnergy w τ) 1 =
      A.val * deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) := by
    simpa only [w, τ, A, mul_one] using
      (canonicalBulkFreeEnergy_densityDilation (T i) (hρ i) (by norm_num : (1 : ℝ) ∈ Ioo 0 2) hPack).2
  filter_upwards [(tendsto_scaledBox (hρ i)).eventually hSi] with b hb j
  refine canonicalFreeEnergyEReal_ge_of_pos_partition v (T i) (fun hj ↦ ?_)
  let B := b.withParticles j
  have hZ : 0 < interactionPartitionFunction (scaledBox (hρ i) B) w τ := by
    change 0 < interactionPartitionFunction (scaledBox (hρ i) B) (v.densityDilation (hρ i))
      (densityDilationTemperature (hρ i) (T i))
    rwa [interactionPartitionFunction_densityDilation]
  have h := hb j
  change ((canonicalFreeEnergy (scaledBox (hρ i) b) w τ + deriv (canonicalBulkFreeEnergy w τ) 1 *
    ((j : ℝ) - b.particles) - ε i * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
      canonicalFreeEnergyEReal (scaledBox (hρ i) B) w τ at h
  rw [canonicalFreeEnergyEReal, ite_eq_left hZ, EReal.coe_le_coe_iff] at h
  rw [show canonicalFreeEnergy (scaledBox (hρ i) b) w τ =
      A.val * canonicalFreeEnergy b v (T i) from canonicalFreeEnergy_scaledBox b v (T i) (hρ i),
    show canonicalFreeEnergy (scaledBox (hρ i) B) w τ =
      A.val * canonicalFreeEnergy B v (T i) from canonicalFreeEnergy_scaledBox B v (T i) (hρ i),
    hDeriv] at h
  change canonicalFreeEnergy b v (T i) + deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) *
    ((j : ℝ) - b.particles) - (ε i / A.val) * |(j : ℝ) - b.particles| ≤ canonicalFreeEnergy B v (T i)
  apply (mul_le_mul_iff_left₀ A.property).1
  calc
    _ = A.val * canonicalFreeEnergy b v (T i) +
        A.val * deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) * ((j : ℝ) - b.particles) -
        ε i * |(j : ℝ) - b.particles| := by field_simp [A.property.ne']
    _ ≤ _ := h.trans_eq (mul_comm _ _)

/-- Scattering-scale bounds on the bulk excess and derivative give global
support in physical units. The slope is the exact physical derivative and
the error per particle is quadratic in the dilated scattering length. -/
theorem eventually_canonicalSharpSupportingLine_of_densityDilation
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0)) {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hBulk : ∀ᶠ i in l,
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      canonicalBulkFreeEnergy w τ 1 + canonicalIdealPressure τ ≤ K * w.scatteringLength ∧
      deriv (canonicalBulkFreeEnergy w τ) 1 ≤ K * w.scatteringLength) :
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i), ∀ j : ℕ,
      let A := canonicalKineticDilationAmplitude (densityDilationScale (hρ i))
      let u := (v.densityDilation (hρ i)).scatteringLength
      ((canonicalFreeEnergy b v (T i) + deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) *
        ((j : ℝ) - b.particles) - (u ^ 2 / A.val) * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (b.withParticles j) v (T i) := by
  let w (i : ι) := v.densityDilation (hρ i)
  let τ (i : ι) := densityDilationTemperature (hρ i) (T i)
  let u (i : ι) := (w i).scatteringLength
  have hu (i : ι) : 0 < u i := (w i).scatteringLength_pos
  obtain ⟨C, _, hAffine⟩ :=
    exists_eventually_canonicalSpecificFreeEnergy_add_idealPressure_ge_of_densityDilation
      v ρ hρ T hρ₀ hβ₀ hβ (K + 1)
  refine eventually_canonicalSharpSupportingLine_of_dilated_support v ρ hρ T hρ₀ (fun i ↦ u i ^ 2) ?_
  exact eventually_canonicalSharpSupportingLine_of_scaled_bounds w τ u (fun i ↦ u i ^ 2)
    (Eventually.of_forall hu) (Eventually.of_forall fun i ↦ sq_pos_of_pos (hu i))
    (fun D _ ↦ eventually_canonicalPacking_densityDilation v ρ hρ hρ₀ D) hBulk ⟨C, hAffine⟩

end
end BoseEinstein

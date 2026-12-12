import BoseEinstein.CanonicalDilationPartition
import BoseEinstein.PhysicalScatteringLengthPositive
import BoseEinstein.TrialUpperCritical

/-! Canonical free energy and scattering lengths in the density-one units. -/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- Native canonical free energy scales with the kinetic energy. -/
theorem canonicalFreeEnergy_canonicalDilation (b : Box) (v : Interaction) (T : Temperature) (s : SideLength) :
    let A := canonicalKineticDilationAmplitude s
    let T' : Temperature := ⟨A.val * T.val, mul_pos A.property T.property⟩
    canonicalFreeEnergy (canonicalDilationBox b s) (v.canonicalDilation s A) T' =
      A.val * canonicalFreeEnergy b v T := by
  intro A T'
  unfold canonicalFreeEnergy
  rw [interactionPartitionFunction_canonicalDilation b v T s]
  change -(A.val * T.val) * Real.log (interactionPartitionFunction b v T) = _
  ring

/-- The native interaction after scaling lengths to density one. -/
def Interaction.densityDilation (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ) : Interaction :=
  let s := densityDilationScale hρ
  v.canonicalDilation s (canonicalKineticDilationAmplitude s)

/-- Native canonical temperature of the box after scaling lengths to density one. -/
def densityDilationTemperature {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) : Temperature :=
  ⟨(scaledInverseTemperature ρ T * rescaledKineticCoefficient)⁻¹,
    inv_pos.2 (mul_pos (scaledInverseTemperature_pos hρ T) rescaledKineticCoefficient_pos)⟩

theorem densityDilationTemperature_val {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    (densityDilationTemperature hρ T).val = (canonicalKineticDilationAmplitude (densityDilationScale hρ)).val * T.val := by
  have h := congrArg Inv.inv (densityDilation_clocks hρ T).1.symm
  simpa only [densityDilationTemperature, canonicalKineticDilationAmplitude, mul_comm (scaledInverseTemperature ρ T),
    mul_inv, inv_inv] using h

/-- The range of the rescaled interaction is the original range scaled by the same spatial factor. -/
theorem confinementRange_densityDilation (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    confinementRange (v.densityDilation hρ) = (densityDilationScale hρ).val * confinementRange v := by
  cases v <;> rfl

/-- Native spatial dilation scales the scattering length by the same factor for both interactions. -/
theorem Interaction.scatteringLength_canonicalKineticDilation (v : Interaction) (s : SideLength) :
    (v.canonicalDilation s (canonicalKineticDilationAmplitude s)).scatteringLength = s.val * v.scatteringLength := by
  cases v with
  | hardSphere a => rfl
  | bounded w =>
    let w' := w.canonicalDilation s (canonicalKineticDilationAmplitude s)
    let V (r : ℝ) := rescaledKineticCoefficient * w.radialValue r
    have hV : (fun r ↦ rescaledKineticCoefficient * w'.radialValue r) = dilatedScatteringPotential V s.val := by
      funext r
      simp only [w', V, BoundedRepulsion.radialValue, BoundedRepulsion.canonicalDilation,
        canonicalKineticDilationAmplitude, dilatedScatteringPotential, smul_smul]
      rw [inv_mul_eq_div]
      ring_nf
    change boundedRadialScatteringLength (fun r ↦ rescaledKineticCoefficient * w'.radialValue r)
      (s.val * w.range) = s.val * boundedRadialScatteringLength V w.range
    rw [hV, boundedRadialScatteringLength_dilation V s.property.ne']

/-- The density rescaling of the scattering length is (aho^{1/3}). -/
theorem Interaction.scatteringLength_densityDilation (v : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    (v.densityDilation hρ).scatteringLength = ρ ^ (1 / 3 : ℝ) * v.scatteringLength := by
  unfold Interaction.densityDilation
  rw [v.scatteringLength_canonicalKineticDilation]
  change (ρ ^ (-(1 / 3 : ℝ)))⁻¹ * v.scatteringLength = _
  rw [Real.rpow_neg hρ.le, inv_inv]

/-- The original physical free energy divided by the manuscript's energy
and volume units is the rescaled canonical specific free energy. -/
theorem canonicalSpecificFreeEnergy_densityDilation (b : Box) (v : Interaction) (T : Temperature)
    {ρ : ℝ} (hρ : 0 < ρ) :
    rescaledKineticCoefficient * canonicalSpecificFreeEnergy (scaledBox hρ b)
      (v.densityDilation hρ) (densityDilationTemperature hρ T) =
      canonicalFreeEnergy b v T / (scaledInverseTemperature ρ T * T.val * (scaledBox hρ b).volume) := by
  let s := densityDilationScale hρ
  let A := canonicalKineticDilationAmplitude s
  let B := scaledBox hρ b
  have hF := canonicalFreeEnergy_canonicalDilation b v T s
  change canonicalFreeEnergy (canonicalDilationBox b s) (v.densityDilation hρ)
    ⟨A.val * T.val, mul_pos A.property T.property⟩ = A.val * canonicalFreeEnergy b v T at hF
  rw [canonicalDilationBox_density b hρ,
    ← show densityDilationTemperature hρ T = ⟨A.val * T.val, mul_pos A.property T.property⟩ from
      Subtype.ext (densityDilationTemperature_val hρ T)] at hF
  have hK : rescaledKineticCoefficient * A.val = (scaledInverseTemperature ρ T * T.val)⁻¹ := by
    have h := (densityDilation_clocks hρ T).1
    dsimp only [A, canonicalKineticDilationAmplitude]
    change s.val ^ 2 / T.val = rescaledKineticCoefficient * scaledInverseTemperature ρ T at h
    have hEq := (div_eq_iff T.property.ne').1 h
    rw [hEq]
    field_simp [rescaledKineticCoefficient_pos.ne', (scaledInverseTemperature_pos hρ T).ne', T.property.ne']
  unfold canonicalSpecificFreeEnergy
  rw [hF]
  change rescaledKineticCoefficient * (A.val * canonicalFreeEnergy b v T / B.volume) = _
  rw [← mul_div_assoc, ← mul_assoc, hK]
  ring

set_option maxHeartbeats 1250000 in
/-- The leading critical free energy in the original physical variables,
with the dilute limit outside the canonical thermodynamic limit. -/
theorem eventually_trialUpper_original_canonicalFreeEnergy_at_critical {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ l (𝓝 0))
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) l (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i),
      let β := scaledInverseTemperature (ρ i) (T i)
      let V := (scaledBox (hρ i) B).volume
      |canonicalFreeEnergy B v (T i) / (β * (T i).val * V) + idealContinuumLogPressure β / β| < ε := by
  intro ε hε
  let w (i : ι) := v.densityDilation (hρ i)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let Rmax := confinementRange v / v.scatteringLength
  have ha := v.scatteringLength_pos
  have hU : Tendsto (fun i ↦ (w i).scatteringLength) l (𝓝 0) := by
    simp_rw [w, Interaction.scatteringLength_densityDilation]
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hUpos : ∀ᶠ i in l, 0 < (w i).scatteringLength := Eventually.of_forall fun i ↦ by
    change 0 < (v.densityDilation (hρ i)).scatteringLength
    rw [Interaction.scatteringLength_densityDilation]
    exact mul_pos (Real.rpow_pos_of_pos (hρ i) _) ha
  have hRange : ∀ᶠ i in l, confinementRange (w i) ≤ Rmax * (w i).scatteringLength := Eventually.of_forall fun i ↦ by
    change confinementRange (v.densityDilation (hρ i)) ≤ Rmax * (v.densityDilation (hρ i)).scatteringLength
    rw [confinementRange_densityDilation, Interaction.densityDilation, Interaction.scatteringLength_canonicalKineticDilation]
    dsimp only [Rmax]
    exact le_of_eq (by field_simp [ha.ne'])
  have hCrit := (trialUpper_canonicalFreeEnergy_at_critical w β (fun _ ↦ 1)
    (fun i ↦ scaledInverseTemperature_pos (hρ i) (T i)) hβ₀ hβ hU hUpos hRange hb tendsto_const_nhds).2 ε hε
  filter_upwards [hCrit] with i hi
  refine ((tendsto_scaledBox (hρ i)).eventually hi).mono fun B hB ↦ ?_
  dsimp only
  rw [← canonicalSpecificFreeEnergy_densityDilation B v (T i) (hρ i)]
  exact hB

end
end BoseEinstein

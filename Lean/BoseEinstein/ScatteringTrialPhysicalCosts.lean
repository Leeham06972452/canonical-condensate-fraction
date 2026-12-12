import BoseEinstein.ScatteringTrialCutoffProfiles
import BoseEinstein.ScatteringTrialPeriodicProfile
import BoseEinstein.ScatteringTrialPeriodicGradient
import BoseEinstein.ScatteringTrialKineticAssemblyFactorial
import BoseEinstein.CanonicalInteractionDilationWeight
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Physical factorial costs of a periodic scattering trial

The ordered-pair and ordered-triple density bounds give the scattering
coefficient and the squared integrated gradient, respectively. The
bounded potential used here is the periodic pair energy of the model.
-/

namespace BoseEinstein

open MeasureTheory Measure Filter Set
open scoped ENNReal

noncomputable section

private instance (L : SideLength) : IsNegInvariant (volume : Measure (Torus L)) where
  neg_eq_self := (measurePreserving_pi
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
    (fun _ ↦ measurePreserving_neg (volume : Measure (AddCircle L.val)))).map_eq

private theorem scatteringTrial_periodicRadialMass (L : SideLength) {R : ℝ} (hR : R < L.val / 2)
    {K : ℝ → ℝ} (hK : Measurable K) (hK₀ : ∀ r, 0 ≤ K r)
    (hSupp : ∀ r, R < r → K r = 0) (hInt : Integrable (fun x : Position ↦ K ‖x‖)) :
    (∫⁻ x : Torus L, ENNReal.ofReal (scatteringTrialPeriodicPair L K x)) =
      ENNReal.ofReal (∫ x : Position, K ‖x‖) := by
  simp only [scatteringTrialPeriodicPair, torusDistance_comm L _ 0]
  exact (scatteringTrial_lintegral_torusDistance_eq_position L 0 hR hK.ennreal_ofReal
      (fun r hr ↦ by rw [hSupp r hr, ENNReal.ofReal_zero])).trans
    (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x ↦ hK₀ ‖x‖)).symm

private theorem hardSphereScatteringTrial_radialMasses (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    let g := scatteringTrialPeriodicPair L (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R))
    (∫⁻ x, ENNReal.ofReal (rescaledKineticCoefficient * g x ^ 2)) = ENNReal.ofReal (a / (1 - a / R)) ∧
    (∫⁻ x, ENNReal.ofReal (g x)) = ENNReal.ofReal (4 * Real.pi * (a * R)) := by
  let g := scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
  let K (r : ℝ) := rescaledKineticCoefficient * g r ^ 2
  have hg := measurable_scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
  have hg₀ := scatteringTrialRadialGradient_nonneg a R (hardSphereRadialExterior a R)
  have hgS r (hr : R < r) := scatteringTrialRadialGradient_eq_zero_of_outer_lt a (hardSphereRadialExterior a R) hr
  have hK : Measurable K := (hg.pow_const 2).const_mul _
  have hK₀ r : 0 ≤ K r := mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)
  have hKS r (hr : R < r) : K r = 0 := by simp [K, g, hgS r hr]
  obtain ⟨hKI, hKM⟩ := hardSphereScatteringRadialEnergy_integral ha haR
  obtain ⟨hgI, hgM⟩ := hardSphereScatteringRadialGradient_integral ha haR
  exact ⟨(scatteringTrial_periodicRadialMass L hR hK hK₀ hKS hKI).trans (congrArg ENNReal.ofReal hKM),
    (scatteringTrial_periodicRadialMass L hR hg hg₀ hgS hgI).trans (congrArg ENNReal.ofReal hgM)⟩

/-- The local lifted hard-sphere derivative has the exact torus kinetic
mass and the exact integrated gradient norm. -/
theorem hardSphereScatteringTrial_periodicMasses (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    let g := scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R)
    (∫⁻ x, ENNReal.ofReal (rescaledKineticCoefficient * g x ^ 2)) = ENNReal.ofReal (a / (1 - a / R)) ∧
    (∫⁻ x, ENNReal.ofReal (g x)) = ENNReal.ofReal (4 * Real.pi * (a * R)) := by
  obtain ⟨hK, hg⟩ := hardSphereScatteringTrial_radialMasses L ha haR hR
  have hAE := ae_hardSphereScatteringTrial_periodicGradient L ha haR hR
  exact ⟨(lintegral_congr_ae (hAE.mono fun _ h ↦
      congrArg (fun s : ℝ ↦ ENNReal.ofReal (rescaledKineticCoefficient * s ^ 2)) h)).trans hK,
    (lintegral_congr_ae (hAE.mono fun _ h ↦ congrArg ENNReal.ofReal h)).trans hg⟩

/-- A bounded ordered-pair density and an integrable radial kernel give
a bound in terms of the full Euclidean mass of the kernel. -/
theorem scatteringTrial_pairFactorial_periodic_le (L : SideLength) {R : ℝ} (hR : R < L.val / 2)
    {ρ : Torus L → Torus L → ℝ≥0∞} {C : ℝ≥0∞} (hρ : ∀ x y, ρ x y ≤ C)
    {K : ℝ → ℝ} (hK : Measurable K) (hK₀ : ∀ r, 0 ≤ K r)
    (hSupp : ∀ r, R < r → K r = 0) (hInt : Integrable (fun x : Position ↦ K ‖x‖)) :
    (∫⁻ x, ∫⁻ y, ρ x y * ENNReal.ofReal (scatteringTrialPeriodicPair L K (x - y))) ≤
      (volume : Measure (Torus L)) univ * C * ENNReal.ofReal (∫ x : Position, K ‖x‖) := by
  have h := scatteringTrial_lintegral_pairFactorial_le (volume : Measure (Torus L)) hρ
    (measurable_scatteringTrialPeriodicPair L hK |>.ennreal_ofReal)
  exact h.trans_eq (by rw [scatteringTrial_periodicRadialMass L hR hK hK₀ hSupp hInt])

/-- A bounded ordered-triple density costs the square of the Euclidean
integral of the displacement gradient. -/
theorem scatteringTrial_tripleFactorial_periodic_le (L : SideLength) {R : ℝ} (hR : R < L.val / 2)
    {ρ : Torus L → Torus L → Torus L → ℝ≥0∞} {C : ℝ≥0∞} (hρ : ∀ x y z, ρ x y z ≤ C)
    {g : ℝ → ℝ} (hg : Measurable g) (hg₀ : ∀ r, 0 ≤ g r)
    (hSupp : ∀ r, R < r → g r = 0) (hInt : Integrable (fun x : Position ↦ g ‖x‖)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, ρ x y z * (ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - y)) *
      ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - z)))) ≤
      (volume : Measure (Torus L)) univ * C * (ENNReal.ofReal (∫ x : Position, g ‖x‖)) ^ 2 := by
  have h := scatteringTrial_lintegral_tripleFactorial_le (volume : Measure (Torus L)) hρ
    (measurable_scatteringTrialPeriodicPair L hg |>.ennreal_ofReal)
  exact h.trans_eq (by rw [scatteringTrial_periodicRadialMass L hR hg hg₀ hSupp hInt])

/-- The hard-sphere trial has the exact scattering coefficient and
an explicit quadratic gradient mass. -/
theorem hardSphereScatteringTrial_factorial_le (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2)
    {ρ₂ : Torus L → Torus L → ℝ≥0∞} {ρ₃ : Torus L → Torus L → Torus L → ℝ≥0∞}
    {C₂ C₃ : ℝ≥0∞} (h₂ : ∀ x y, ρ₂ x y ≤ C₂) (h₃ : ∀ x y z, ρ₃ x y z ≤ C₃) :
    let g := scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
    let K (r : ℝ) := rescaledKineticCoefficient * g r ^ 2
    let V := (volume : Measure (Torus L)) univ
    (∫⁻ x, ∫⁻ y, ρ₂ x y * ENNReal.ofReal (scatteringTrialPeriodicPair L K (x - y))) ≤
      V * C₂ * ENNReal.ofReal (a / (1 - a / R)) ∧
    (∫⁻ x, ∫⁻ y, ∫⁻ z, ρ₃ x y z * (ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - y)) *
      ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - z)))) ≤
      V * C₃ * (ENNReal.ofReal ((4 * Real.pi) * (a * R))) ^ 2 := by
  let g := scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
  let K (r : ℝ) := rescaledKineticCoefficient * g r ^ 2
  have hg := measurable_scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)
  have hK : Measurable K := (hg.pow_const 2).const_mul _
  obtain ⟨hKM, hgM⟩ := hardSphereScatteringTrial_radialMasses L ha haR hR
  refine ⟨(scatteringTrial_lintegral_pairFactorial_le (volume : Measure (Torus L)) h₂
    (measurable_scatteringTrialPeriodicPair L hK).ennreal_ofReal).trans_eq ?_,
    (scatteringTrial_lintegral_tripleFactorial_le (volume : Measure (Torus L)) h₃
      (measurable_scatteringTrialPeriodicPair L hg).ennreal_ofReal).trans_eq ?_⟩
  · rw [show (∫⁻ x, ENNReal.ofReal (scatteringTrialPeriodicPair L K x)) = _ from hKM]
  · rw [hgM]

private theorem boundedScatteringTrial_radialData (L : SideLength) {R : ℝ}
    (w : BoundedRepulsion) (hwR : w.range ≤ R) (hR : R < L.val / 2) :
    let f := scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R)
    let g := scatteringTrialPeriodicPair L (scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R))
    let K (x : Torus L) := rescaledKineticCoefficient * g x ^ 2 + w.periodize L x / 2 * f x ^ 2
    let a := boundedRadialScatteringLength w.radialValue w.range
    Measurable K ∧ Measurable g ∧
      (∫⁻ x, ENNReal.ofReal (K x)) = ENNReal.ofReal (a / (1 - a / R)) ∧
      (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  obtain ⟨B, hB⟩ := w.bounded
  let f := boundedScatteringRadialCutoff w.radialValue R
  let g := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R)
  let K (r : ℝ) := rescaledKineticCoefficient * g r ^ 2 + w.radialValue r / 2 * f r ^ 2
  have hW r : w.radialValue r ∈ Icc (0 : ℝ) B := ⟨w.nonnegative _, hB _⟩
  have hWS r (hr : w.range < r) := w.radialValue_eq_zero_of_range_lt hr
  have hf := continuous_boundedScatteringRadialCutoff w.measurable_radialValue hW w.range_pos hWS hwR
  have hg := measurable_scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R)
  have hg₀ := scatteringTrialRadialGradient_nonneg 0 R (boundedScatteringRadialInterior w.radialValue R)
  have hgS r (hr : R < r) := scatteringTrialRadialGradient_eq_zero_of_outer_lt 0
    (boundedScatteringRadialInterior w.radialValue R) hr
  have hK : Measurable K := ((hg.pow_const 2).const_mul _).add
    ((w.measurable_radialValue.div_const 2).mul (hf.measurable.pow_const 2))
  have hK₀ r : 0 ≤ K r := add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
    (mul_nonneg (div_nonneg (hW r).1 (by norm_num)) (sq_nonneg _))
  have hKS r (hr : R < r) : K r = 0 := by simp [K, g, hgS r hr, hWS r (hwR.trans_lt hr)]
  obtain ⟨hKI, hKM⟩ := boundedScatteringRadialEnergy_integral w.measurable_radialValue hW w.range_pos hWS hwR
  obtain ⟨hgI, hgM⟩ := boundedScatteringRadialGradient_integral w.measurable_radialValue hW w.range_pos hWS hwR
  dsimp only
  simp_rw [w.periodize_eq_radial_torusDistance L (hwR.trans_lt hR)]
  exact ⟨measurable_scatteringTrialPeriodicPair L hK, measurable_scatteringTrialPeriodicPair L hg,
    (scatteringTrial_periodicRadialMass L hR hK hK₀ hKS hKI).trans (congrArg ENNReal.ofReal hKM),
    (scatteringTrial_periodicRadialMass L hR hg hg₀ hgS hgI).le.trans (ENNReal.ofReal_le_ofReal hgM)⟩

/-- The local lifted bounded-potential derivative has the exact torus
pair energy and a quadratic bound on the integrated gradient norm. -/
theorem boundedScatteringTrial_periodicMasses (L : SideLength) {R : ℝ}
    (w : BoundedRepulsion) (hwR : w.range ≤ R) (hR : R < L.val / 2) :
    let f := boundedScatteringRadialCutoff w.radialValue R
    let g := scatteringTrialPeriodicGradient L f
    let a := boundedRadialScatteringLength w.radialValue w.range
    (∫⁻ x, ENNReal.ofReal (rescaledKineticCoefficient * g x ^ 2 +
      w.periodize L x / 2 * scatteringTrialPeriodicPair L f x ^ 2)) = ENNReal.ofReal (a / (1 - a / R)) ∧
    (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  obtain ⟨_, _, hK, hg⟩ := boundedScatteringTrial_radialData L w hwR hR
  obtain ⟨C, hC⟩ := w.bounded
  have hAE := ae_boundedScatteringTrial_periodicGradient L w.measurable_radialValue
    (fun r ↦ show w.radialValue r ∈ Icc 0 C from ⟨w.nonnegative _, hC _⟩) w.range_pos hwR hR
  exact ⟨(lintegral_congr_ae (hAE.mono fun x h ↦
    congrArg (fun s : ℝ ↦ ENNReal.ofReal (rescaledKineticCoefficient * s ^ 2 + w.periodize L x / 2 *
      scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff w.radialValue R) x ^ 2)) h)).trans hK,
    (lintegral_congr_ae (hAE.mono fun _ h ↦ congrArg ENNReal.ofReal h)).le.trans hg⟩

/-- The bounded-potential trial has the normalized scattering
coefficient and the same quadratic order in the gradient mass. -/
theorem boundedScatteringTrial_factorial_le (L : SideLength) {R : ℝ}
    (w : BoundedRepulsion) (hwR : w.range ≤ R) (hR : R < L.val / 2)
    {ρ₂ : Torus L → Torus L → ℝ≥0∞} {ρ₃ : Torus L → Torus L → Torus L → ℝ≥0∞}
    {C₂ C₃ : ℝ≥0∞} (h₂ : ∀ x y, ρ₂ x y ≤ C₂) (h₃ : ∀ x y z, ρ₃ x y z ≤ C₃) :
    let f := boundedScatteringRadialCutoff w.radialValue R
    let g := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior w.radialValue R)
    let K (x : Torus L) := rescaledKineticCoefficient * scatteringTrialPeriodicPair L g x ^ 2 +
      w.periodize L x / 2 * scatteringTrialPeriodicPair L f x ^ 2
    let V := (volume : Measure (Torus L)) univ
    let a := boundedRadialScatteringLength w.radialValue w.range
    (∫⁻ x, ∫⁻ y, ρ₂ x y * ENNReal.ofReal (K (x - y))) ≤ V * C₂ * ENNReal.ofReal (a / (1 - a / R)) ∧
    (∫⁻ x, ∫⁻ y, ∫⁻ z, ρ₃ x y z * (ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - y)) *
      ENNReal.ofReal (scatteringTrialPeriodicPair L g (x - z)))) ≤
      V * C₃ * (ENNReal.ofReal (4 * Real.pi * R ^ 2)) ^ 2 := by
  obtain ⟨hK, hg, hKM, hgM⟩ := boundedScatteringTrial_radialData L w hwR hR
  refine ⟨(scatteringTrial_lintegral_pairFactorial_le (volume : Measure (Torus L)) h₂
    hK.ennreal_ofReal).trans_eq ?_,
    (scatteringTrial_lintegral_tripleFactorial_le (volume : Measure (Torus L)) h₃ hg.ennreal_ofReal).trans ?_⟩
  · rw [hKM]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hgM 2) zero_le

/-- The manuscript's interaction multiplies the physically dilated
potential by the rescaled kinetic coefficient. Its radial profile and
scattering length agree exactly with the existing dilation model. -/
theorem BoundedRepulsion.canonicalDilation_scatteringTrial_data (v : BoundedRepulsion)
    (s : SideLength) :
    let A : SideLength := ⟨rescaledKineticCoefficient / s.val ^ 2,
      div_pos rescaledKineticCoefficient_pos (sq_pos_of_pos s.property)⟩
    let w := v.canonicalDilation s A
    w.radialValue = v.rescaledRadialValue s.val ∧
    boundedRadialScatteringLength w.radialValue w.range = s.val * v.scatteringLength := by
  dsimp only
  have hRadial : (v.canonicalDilation s ⟨rescaledKineticCoefficient / s.val ^ 2,
      div_pos rescaledKineticCoefficient_pos (sq_pos_of_pos s.property)⟩).radialValue =
      v.rescaledRadialValue s.val := by
    funext r
    simp only [BoundedRepulsion.radialValue, BoundedRepulsion.canonicalDilation, BoundedRepulsion.rescaledRadialValue,
      dilatedScatteringPotential, smul_smul, inv_mul_eq_div]
    ring
  refine ⟨hRadial, ?_⟩
  rw [hRadial]
  exact boundedRadialScatteringLength_dilation _ s.property.ne' _

end
end BoseEinstein

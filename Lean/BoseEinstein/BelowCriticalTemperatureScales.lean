import BoseEinstein.BelowCriticalDensityUnitRectangles

/-! # Temperature parameters along dilute sequences -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- Multiplying the ideal transition temperature by the squared density
length gives the transition temperature at unit density. -/
theorem densityLength_sq_mul_idealTemperature {ρ : ℝ} (hρ : 0 < ρ) :
    densityLength ρ ^ 2 * idealTemperature ρ = idealTemperature 1 := by
  have hCrit : idealTemperature ρ = ρ ^ (2 / 3 : ℝ) * idealTemperature 1 := by
    unfold idealTemperature
    rw [Real.div_rpow hρ.le zetaThreeHalves_pos.le, Real.div_rpow zero_le_one zetaThreeHalves_pos.le,
      Real.one_rpow]
    ring
  rw [hCrit, densityLength, ← Real.rpow_two, ← Real.rpow_mul hρ.le,
    show (-(1 / 3 : ℝ)) * 2 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hρ.le,
    ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ _).ne', one_mul]

/-- The actual canonical temperature on the rescaled box is the reduced
temperature in native density-one units. -/
theorem densityDilationTemperature_eq_reducedTemperature {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    (densityDilationTemperature hρ T).val = idealTemperature 1 * (T.val / idealTemperature ρ) := by
  rw [densityDilationTemperature_val]
  change (((densityLength ρ)⁻¹) ^ 2)⁻¹ * T.val = _
  rw [inv_pow, inv_inv, ← densityLength_sq_mul_idealTemperature hρ]
  field_simp [(idealTemperature_pos hρ).ne']

/-- The inverse temperature in the manuscript's energy units includes
the factor `4π` relative to the native inverse temperature. -/
theorem scaledInverseTemperature_eq_reducedTemperature {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature) :
    scaledInverseTemperature ρ T = (4 * Real.pi) / (idealTemperature 1 * (T.val / idealTemperature ρ)) := by
  rw [scaledInverseTemperature, ← densityLength_sq_mul_idealTemperature hρ]
  congr 1
  field_simp [(idealTemperature_pos hρ).ne']

/-- Positive limiting reduced temperature gives a finite native inverse
temperature and a finite inverse temperature in the manuscript's units. -/
theorem tendsto_inverseTemperatures_of_reducedTemperature {ι : Type*} {F : Filter ι}
    (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i) {θ : ℝ} (hθ : 0 < θ)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    Tendsto (fun i ↦ (densityDilationTemperature (hρ i) (T i)).val⁻¹) F
      (𝓝 (idealTemperature 1 * θ)⁻¹) ∧
    Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) F
      (𝓝 ((4 * Real.pi) / (idealTemperature 1 * θ))) := by
  have hDen := hRatio.const_mul (idealTemperature 1)
  have hNonzero := (mul_pos (idealTemperature_pos one_pos) hθ).ne'
  constructor
  · simpa only [densityDilationTemperature_eq_reducedTemperature] using hDen.inv₀ hNonzero
  · simp_rw [fun i ↦ scaledInverseTemperature_eq_reducedTemperature (hρ i) (T i)]
    exact (tendsto_const_nhds (x := (4 * Real.pi : ℝ))).div hDen hNonzero

/-- At zero limiting reduced temperature, the true native inverse
temperature diverges along the original sequence. -/
theorem tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero {ι : Type*} {F : Filter ι}
    (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 0)) :
    Tendsto (fun i ↦ (densityDilationTemperature (hρ i) (T i)).val⁻¹) F atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i ↦ (densityDilationTemperature (hρ i) (T i)).property⟩
  simpa only [densityDilationTemperature_eq_reducedTemperature, mul_zero] using
    hRatio.const_mul (idealTemperature 1)

/-- Every strictly below-critical reduced-temperature limit gives a fixed
positive lower bound on the native inverse temperature. -/
theorem eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one {ι : Type*} {F : Filter ι}
    (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i) {θ : ℝ} (hθ : θ < 1)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    ∀ᶠ i in F, (idealTemperature 1)⁻¹ ≤ (densityDilationTemperature (hρ i) (T i)).val⁻¹ := by
  filter_upwards [hRatio.eventually_lt_const hθ] with i hi
  apply inv_anti₀ (densityDilationTemperature (hρ i) (T i)).property
  rw [densityDilationTemperature_eq_reducedTemperature]
  exact mul_le_of_le_one_right (idealTemperature_pos one_pos).le hi.le

/-- The thermal and condensate fractions converge along the same sequence
as the reduced temperature, including when that temperature tends to zero. -/
theorem tendsto_idealDensities_of_reducedTemperature {ι : Type*} {F : Filter ι}
    (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i) {θ : ℝ}
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) F
      (𝓝 (θ ^ (3 / 2 : ℝ))) ∧
    Tendsto (fun i ↦ idealFraction (ρ i) (T i)) F (𝓝 (max (1 - θ ^ (3 / 2 : ℝ)) 0)) := by
  have hPow := (Real.continuousAt_rpow_const θ (3 / 2) (Or.inr (by norm_num))).tendsto.comp hRatio
  constructor
  · simpa only [scaledIdealDensity_eq (hρ _) (T _), Function.comp_def] using hPow
  · simpa only [idealFraction, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hPow).max (tendsto_const_nhds (x := (0 : ℝ)))

end
end BoseEinstein

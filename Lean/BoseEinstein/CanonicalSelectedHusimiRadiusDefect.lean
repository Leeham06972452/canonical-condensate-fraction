import BoseEinstein.HusimiWeylRadial

/-!
# Quantitative fixed-radius low field from the physical circular law
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal

noncomputable section

open private integral_norm_le_sqrt_integral_norm_sq from BoseEinstein.LocalStateWeylSpatialAverage

private theorem integral_abs_le_sqrt_integral_sq {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {f : ℂ → ℝ} (hf : Measurable f) (h2 : Integrable (fun z ↦ (f z) ^ 2) μ) :
    (∫ z, |f z| ∂μ) ≤ Real.sqrt (∫ z, (f z) ^ 2 ∂μ) := by
  have hC : MemLp (fun z ↦ (f z : ℂ)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable).mpr
      (by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2)
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using integral_norm_le_sqrt_integral_norm_sq hC

private theorem radialDistance_sq_le {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    (q - t) ^ 2 ≤ |q ^ 2 - t ^ 2| := by
  have h : |q - t| ≤ q + t := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |q - t| * |q - t| := by rw [abs_mul_abs_self, pow_two]
    _ ≤ |q - t| * (q + t) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by rw [← abs_of_nonneg (add_nonneg hq ht), ← abs_mul]; ring_nf

/-- An (L^2) defect for the squared radius bounds the characteristic
error by the fourth root, uniformly down to zero condensate density. -/
theorem norm_integral_husimiFieldPhase_sub_circle_le_of_squaredRadius {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ) (a : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hD : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2 - d) ^ 2) μ) :
    ‖(∫ z, husimiFieldPhase a z ∂μ) -
      ∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (Real.sqrt d : ℂ)) ∂husimiPhaseHaar‖ ≤
      (2 * ‖a‖) * Real.sqrt (Real.sqrt (∫ z, (‖z‖ ^ 2 - d) ^ 2 ∂μ)) := by
  let t := Real.sqrt d
  let R (z : ℂ) := ‖z‖ - t
  let Q (z : ℂ) := ‖z‖ ^ 2 - d
  have hQ : Measurable Q := (continuous_norm.pow 2 |>.sub continuous_const).measurable
  have hR : Measurable R := (continuous_norm.sub continuous_const).measurable
  have hQp : MemLp Q 2 μ := (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mpr hD
  have hQ1 : Integrable (fun z ↦ |Q z|) μ := by
    simpa only [Real.norm_eq_abs] using (hQp.integrable (by norm_num)).norm
  have hPoint (z : ℂ) : (R z) ^ 2 ≤ |Q z| := by
    change (‖z‖ - Real.sqrt d) ^ 2 ≤ _
    rw [show |Q z| = |‖z‖ ^ 2 - (Real.sqrt d) ^ 2| by rw [Real.sq_sqrt hd]]
    exact radialDistance_sq_le (norm_nonneg _) (Real.sqrt_nonneg _)
  have hR2 : Integrable (fun z ↦ (R z) ^ 2) μ := hQ1.mono' (hR.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (R z))] using hPoint z))
  have hRp : MemLp R 2 μ := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr hR2
  have hR1 : Integrable (fun z ↦ |R z|) μ := by
    simpa only [Real.norm_eq_abs] using (hRp.integrable (by norm_num)).norm
  refine (norm_integral_husimiFieldPhase_sub_circle_le hμ a t hR1).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (norm_nonneg _))
  refine (integral_abs_le_sqrt_integral_sq hR hR2).trans (Real.sqrt_le_sqrt ?_)
  exact (integral_mono_ae hR2 hQ1 (Eventually.of_forall hPoint)).trans
    (integral_abs_le_sqrt_integral_sq hQ hD)

variable {b : Box} {v : Interaction}

/-- The low field factor of the actual fixed-sector Husimi law is close to
the fixed-radius phase law whenever the squared-radius defect is small. -/
theorem SectorSpectralTrial.norm_integral_husimiLowField_sub_circle_le
    (s : SectorSpectralTrial b v) (S T : Finset Mode) (a : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hD : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2 - d) ^ 2) (s.husimiLowFieldMeasure S T)) :
    ‖(∫ z, husimiLowFieldCharacteristic b.side S a z ∂(s.selectedHusimiSplitMeasure S T).fst) -
      ∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (Real.sqrt d : ℂ)) ∂husimiPhaseHaar‖ ≤
      (2 * ‖a‖) * Real.sqrt (Real.sqrt (∫ z, (‖z‖ ^ 2 - d) ^ 2 ∂s.husimiLowFieldMeasure S T)) := by
  have h := norm_integral_husimiFieldPhase_sub_circle_le_of_squaredRadius
    (fun u ↦ s.husimiLowFieldMeasure_map_rotate S T u.norm_coe) a hd hD
  have hL : (∫ z, husimiFieldPhase a z ∂s.husimiLowFieldMeasure S T) =
      ∫ z, husimiLowFieldCharacteristic b.side S a z ∂(s.selectedHusimiSplitMeasure S T).fst :=
    s.integral_husimiLowFieldMeasure_characteristic S T a
  rw [hL] at h
  exact h

end
end BoseEinstein


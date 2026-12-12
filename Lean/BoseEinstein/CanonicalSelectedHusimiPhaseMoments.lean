import BoseEinstein.CanonicalSelectedHusimiRadiusDefect

/-!
# Converting low-field moment bounds into a canonical phase law
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {b : Box} {v : Interaction}

/-- A first intensity moment and a fourth moment upper bound give a
fourth-root rate to the fixed-radius circular phase. -/
theorem SectorSpectralTrial.norm_integral_husimiLowField_sub_circle_le_of_moments
    (s : SectorSpectralTrial b v) (S T : Finset Mode) (a : ℂ)
    {d ε₂ ε₄ : ℝ} (hd : 0 ≤ d)
    (hInt₂ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (s.husimiLowFieldMeasure S T))
    (hInt₄ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (s.husimiLowFieldMeasure S T))
    (h₂ : d - ε₂ ≤ ∫ z, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure S T)
    (h₄ : (∫ z, ‖z‖ ^ 4 ∂s.husimiLowFieldMeasure S T) ≤ d ^ 2 + ε₄) :
    ‖(∫ z, husimiLowFieldCharacteristic b.side S a z ∂(s.selectedHusimiSplitMeasure S T).fst) -
      ∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (Real.sqrt d : ℂ)) ∂husimiPhaseHaar‖ ≤
      (2 * ‖a‖) * Real.sqrt (Real.sqrt (ε₄ + 2 * d * ε₂)) := by
  let μ := s.husimiLowFieldMeasure S T
  have hpoly (z : ℂ) : (‖z‖ ^ 2 - d) ^ 2 = ‖z‖ ^ 4 - (2 * d) * ‖z‖ ^ 2 + d ^ 2 := by ring
  have hInt : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2 - d) ^ 2) μ := by
    simp_rw [hpoly]
    exact (hInt₄.sub (hInt₂.const_mul _)).add (integrable_const _)
  have h := s.norm_integral_husimiLowField_sub_circle_le S T a hd hInt
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)) (by positivity))
  change (∫ z, (‖z‖ ^ 2 - d) ^ 2 ∂μ) ≤ _
  simp_rw [hpoly]
  have hIntScaled : Integrable (fun z : ℂ ↦ (2 * d) * ‖z‖ ^ 2) μ := hInt₂.const_mul _
  have hIntDiff : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4 - (2 * d) * ‖z‖ ^ 2) μ := hInt₄.sub hIntScaled
  have hIntConst : Integrable (fun _ : ℂ ↦ d ^ 2) μ := integrable_const _
  rw [integral_add hIntDiff hIntConst, integral_sub
    (show Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) μ from hInt₄) hIntScaled,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hLower := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * d by positivity)
  linarith only [hLower, h₄]

end
end BoseEinstein


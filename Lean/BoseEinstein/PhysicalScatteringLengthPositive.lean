import BoseEinstein.ScatteringTrialCutoffProfiles
import BoseEinstein.TrialUpperCanonical

/-! A nonzero bounded repulsion has strictly positive scattering length. -/

namespace BoseEinstein

open MeasureTheory Set
open private scatteringReducedCoefficient_bounded from BoseEinstein.ScatteringTrialCutoffProfiles

noncomputable section

set_option maxHeartbeats 850000 in
/-- Positivity of the scattering length follows from the positive
potential energy of the regular scattering profile. -/
theorem BoundedRepulsion.scatteringLength_pos (v : BoundedRepulsion) : 0 < v.scatteringLength := by
  let c := rescaledKineticCoefficient
  let V (r : ℝ) := c * v.radialValue r
  let q := scatteringReducedCoefficient V
  let R := v.range
  let f := boundedScatteringRadialCutoff V R
  let g := scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior V R)
  let E (x : Position) := c * g ‖x‖ ^ 2 + V ‖x‖ / 2 * f ‖x‖ ^ 2
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hR : 0 < R := v.range_pos
  obtain ⟨C, hC⟩ := v.bounded
  have hM : Measurable V := v.measurable_radialValue.const_mul c
  have hV (r : ℝ) : V r ∈ Icc 0 (c * C) :=
    ⟨mul_nonneg hc.le (v.nonnegative _), mul_le_mul_of_nonneg_left (hC _) hc.le⟩
  have hSupp (r : ℝ) (hr : R < r) : V r = 0 := by
    simp only [V, v.radialValue_eq_zero_of_range_lt hr, mul_zero]
  have hqM : Measurable q := hM.div_const (2 * c)
  have hqB := scatteringReducedCoefficient_bounded hV
  have hf (r : ℝ) (hr : 0 ≤ r) : 0 < f r := by
    by_cases h : r ≤ R
    · change 0 < boundedScatteringRadialCutoff V R r
      rw [boundedScatteringRadialCutoff, ite_eq_left h, boundedScatteringRadialInterior]
      exact mul_pos (div_pos hR (hR.trans_le (scatteringReducedSolution_bounds hqM hqB hR.le).1))
        (zero_lt_one.trans_le (scatteringRadialRatio_bounds hqM hqB hr).1)
    · rw [show f r = 1 from boundedScatteringRadialCutoff_eq_one (lt_of_not_ge h)]
      exact zero_lt_one
  have hE₀ (x : Position) : 0 ≤ E x := add_nonneg (mul_nonneg hc.le (sq_nonneg _))
    (mul_nonneg (div_nonneg (hV _).1 (by norm_num)) (sq_nonneg _))
  have hIncl : {x : Position | 0 < v.value x} ⊆ Function.support E := by
    intro x hx
    have hVx : 0 < V ‖x‖ := by
      change 0 < c * v.radialValue ‖x‖
      rw [v.radialValue_norm]
      exact mul_pos hc hx
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hc.le (sq_nonneg _))
      (mul_pos (half_pos hVx) (sq_pos_of_pos (hf ‖x‖ (norm_nonneg _))))).ne'
  obtain ⟨hInt, hEq⟩ := boundedScatteringRadialEnergy_integral hM hV hR hSupp le_rfl
  have hPos : 0 < ∫ x, E x := (integral_pos_iff_support_of_nonneg hE₀ hInt).2
    (v.nonzero_measure.trans_le (measure_mono hIncl))
  change 0 < boundedRadialScatteringLength V R
  change 0 < ∫ x, E x at hPos
  rw [show (∫ x, E x) = boundedRadialScatteringLength V R / (1 - boundedRadialScatteringLength V R / R) from hEq] at hPos
  have hDen := sub_pos.2 ((div_lt_one hR).2 (boundedRadialScatteringLength_nonneg_lt hM hV hR).2)
  simpa only [zero_mul] using (lt_div_iff₀ hDen).1 hPos

/-- The physical interactions in the model have positive scattering length. -/
theorem Interaction.scatteringLength_pos (v : Interaction) : 0 < v.scatteringLength := by
  cases v with
  | bounded w => exact w.scatteringLength_pos
  | hardSphere a => exact a.property

end
end BoseEinstein

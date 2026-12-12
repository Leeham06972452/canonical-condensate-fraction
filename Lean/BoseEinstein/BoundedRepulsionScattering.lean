import BoseEinstein.ScatteringDilation

/-!
# Radial scattering for the physical interaction model

The radial lift recovers the position potential exactly. Multiplying
the potential by the kinetic conversion factor and dilating space
recovers the scattering length at the rescaled density.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- The radial representative of the physical bounded repulsion. -/
def BoundedRepulsion.radialValue (v : BoundedRepulsion) (r : ℝ) : ℝ :=
  v.value (r • EuclideanSpace.basisFun (Fin 3) ℝ 0)

theorem BoundedRepulsion.measurable_radialValue (v : BoundedRepulsion) : Measurable v.radialValue :=
  v.measurable.comp (continuous_id.smul continuous_const).measurable

theorem BoundedRepulsion.radialValue_norm (v : BoundedRepulsion) (x : Position) :
    v.radialValue ‖x‖ = v.value x := by
  apply v.radial
  rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, Real.norm_of_nonneg (norm_nonneg _)]

theorem BoundedRepulsion.radialValue_eq_zero_of_range_lt (v : BoundedRepulsion)
    {r : ℝ} (hr : v.range < r) : v.radialValue r = 0 := by
  have hp := v.range_pos.trans hr
  apply v.zero_outside
  rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, Real.norm_of_nonneg hp.le]
  exact hr

/-- The scattering length for the physical convention
`(-2 Δ + v) f = 0`. -/
def BoundedRepulsion.scatteringLength (v : BoundedRepulsion) : ℝ :=
  boundedRadialScatteringLength (fun r ↦ rescaledKineticCoefficient * v.radialValue r) v.range

/-- The radial potential in the rescaled kinetic convention after a
spatial dilation by `s`. -/
def BoundedRepulsion.rescaledRadialValue (v : BoundedRepulsion) (s r : ℝ) : ℝ :=
  dilatedScatteringPotential (fun t ↦ rescaledKineticCoefficient * v.radialValue t) s r

theorem BoundedRepulsion.scatteringLength_nonneg_lt_range (v : BoundedRepulsion) :
    0 ≤ v.scatteringLength ∧ v.scatteringLength < v.range := by
  obtain ⟨C, hC⟩ := v.bounded
  exact boundedRadialScatteringLength_nonneg_lt
    (v.measurable_radialValue.const_mul rescaledKineticCoefficient)
    (fun r ↦ ⟨mul_nonneg rescaledKineticCoefficient_pos.le (v.nonnegative _),
      mul_le_mul_of_nonneg_left (hC _) rescaledKineticCoefficient_pos.le⟩) v.range_pos

/-- The physical bounded potential after dilation has a normalized
scattering profile of length `s * a` at every exterior radius. -/
theorem BoundedRepulsion.hasNormalizedScatteringProfile_rescaled (v : BoundedRepulsion)
    {s R : ℝ} (hs : 0 < s) (hR : s * v.range ≤ R) :
    HasNormalizedScatteringProfile (v.rescaledRadialValue s) (s * v.scatteringLength) R := by
  let V (r : ℝ) := rescaledKineticCoefficient * v.radialValue r
  have hMeas : Measurable V := v.measurable_radialValue.const_mul rescaledKineticCoefficient
  obtain ⟨C, hC⟩ := v.bounded
  have hMeas' : Measurable (v.rescaledRadialValue s) :=
    (hMeas.comp (measurable_id.div_const s)).div_const (s ^ 2)
  have hV (r : ℝ) : v.rescaledRadialValue s r ∈ Icc (0 : ℝ) (rescaledKineticCoefficient * C / s ^ 2) :=
    ⟨div_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (v.nonnegative _)) (sq_nonneg s),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) rescaledKineticCoefficient_pos.le)
        (sq_nonneg s)⟩
  have hSupp (r : ℝ) (hr : s * v.range < r) : v.rescaledRadialValue s r = 0 := by
    have h := v.radialValue_eq_zero_of_range_lt ((lt_div_iff₀ hs).2 (by simpa only [mul_comm] using hr))
    simp only [BoundedRepulsion.rescaledRadialValue, dilatedScatteringPotential, h, mul_zero, zero_div]
  have h := hasNormalizedScatteringProfile_of_bounded hMeas' hV (mul_pos hs v.range_pos) hSupp hR
  change HasNormalizedScatteringProfile (v.rescaledRadialValue s)
    (boundedRadialScatteringLength (dilatedScatteringPotential V s) (s * v.range)) R at h
  rw [boundedRadialScatteringLength_dilation V hs.ne'] at h
  exact h

end
end BoseEinstein

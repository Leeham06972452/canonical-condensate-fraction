import BoseEinstein.LocalRadialRepulsion
import BoseEinstein.LocalCubeRadialCoercivity
import BoseEinstein.PhysicalStepScattering

/-!
# Physical range and mass in the sharp scattering estimate
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set

noncomputable section

/-- Full mass of the half potential in physical scattering units. -/
def BoundedRepulsion.sharpScatteringMass (v : BoundedRepulsion) : ℝ :=
  (rescaledKineticCoefficient / 2) *
    ∫ z : Fin 3 → ℝ, v.radialValue (positionDisplacementNorm z)

theorem BoundedRepulsion.sharpScatteringMass_nonneg (v : BoundedRepulsion) :
    0 ≤ v.sharpScatteringMass :=
  mul_nonneg (div_nonneg rescaledKineticCoefficient_pos.le (by norm_num))
    (integral_nonneg fun _ ↦ v.radialValue_nonnegative _)

/-- The exact mass scaling in three spatial dimensions. -/
theorem BoundedRepulsion.integral_rescaledSharpScatteringPotential (v : BoundedRepulsion)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Position ↦ v.rescaledRadialValue s ‖x‖ / 2) ∧
      (∫ x : Position, v.rescaledRadialValue s ‖x‖ / 2) = s * v.sharpScatteringMass := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let V := localScaledRadialPotential v.radialValue s 0
  let c := rescaledKineticCoefficient / 2
  have hE : MeasurePreserving e (volume : Measure Position) volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hEq (x : Position) : v.rescaledRadialValue s ‖x‖ / 2 = c * V (e x) := by
    change (rescaledKineticCoefficient * v.radialValue (‖x‖ / s) / s ^ 2) / 2 =
      c * ((s ^ 2)⁻¹ * v.radialValue (positionDisplacementNorm (WithLp.ofLp x - 0) / s))
    rw [sub_zero, ← positionNorm_eq_displacement]
    dsimp only [c]
    ring
  have hV : Integrable V :=
    integrable_localScaledRadialPotential v.radialValue hs 0 v.integrable_cartesian_radialValue
  constructor
  · simp only [hEq]
    exact (hE.integrable_comp_of_integrable hV).const_mul c
  · simp only [hEq, integral_const_mul]
    rw [hE.integral_comp' V, integral_localScaledRadialPotential v.radialValue hs 0 v.measurable_radialValue]
    unfold BoundedRepulsion.sharpScatteringMass
    dsimp only [c]
    ring

/-- The potential mass charged in any local ball is bounded by the full
mass after dilation. -/
theorem BoundedRepulsion.setIntegral_rescaledSharpScatteringPotential_le (v : BoundedRepulsion)
    {s l : ℝ} (hs : 0 < s) :
    (∫ x in ball (0 : Position) l, v.rescaledRadialValue s ‖x‖ / 2) ≤
      s * v.sharpScatteringMass := by
  obtain ⟨hInt, hMass⟩ := v.integral_rescaledSharpScatteringPotential hs
  rw [← hMass]
  exact setIntegral_le_integral hInt (Eventually.of_forall fun _ ↦
    div_nonneg (div_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (v.radialValue_nonnegative _))
      (sq_nonneg s)) (by norm_num))

/-- A fixed local radius can be chosen before the dilute parameter. This
gives a range strictly inside the annulus and the same linear bounds for
a general bounded potential and a fixed bounded hard-sphere comparison. -/
theorem BoundedRepulsion.exists_sharpScattering_rescaled_parameters (v : BoundedRepulsion)
    {aPhys l : ℝ} (hPhys : 0 < aPhys) (hl : 0 < l) :
    ∃ u₀ > (0 : ℝ), ∀ {u : ℝ}, 0 < u → u ≤ u₀ →
      let s := u / aPhys
      let r₀ := s * v.range
      let a := s * v.scatteringLength
      u ≤ l ∧ 0 ≤ a ∧ a < r₀ ∧ r₀ < l / 2 ∧
        (∫ x in ball (0 : Position) l, v.rescaledRadialValue s ‖x‖ / 2) ≤
          (v.sharpScatteringMass / aPhys) * u ∧
        ∀ r ∈ Ioo (l / 2) l, HasNormalizedScatteringProfile (v.rescaledRadialValue s) a r := by
  let u₀ := min l (l * aPhys / (4 * v.range))
  have hu₀ : 0 < u₀ := lt_min hl (div_pos (mul_pos hl hPhys) (mul_pos (by norm_num) v.range_pos))
  refine ⟨u₀, hu₀, fun {u} hu hU ↦ ?_⟩
  dsimp only
  have hs : 0 < u / aPhys := div_pos hu hPhys
  have hRange : (u / aPhys) * v.range < l / 2 := by
    have hU' : u ≤ l * aPhys / (4 * v.range) := hU.trans (min_le_right _ _)
    have hProd := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) v.range_pos)).1 hU'
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hPhys).2
    nlinarith only [hProd, mul_pos hl hPhys]
  have ha := v.scatteringLength_nonneg_lt_range
  refine ⟨hU.trans (min_le_left _ _), mul_nonneg hs.le ha.1, mul_lt_mul_of_pos_left ha.2 hs,
    hRange, ?_, ?_⟩
  · exact (v.setIntegral_rescaledSharpScatteringPotential_le (l := l) hs).trans_eq (by ring)
  · exact fun r hr ↦ v.hasNormalizedScatteringProfile_rescaled hs (hRange.trans hr.1).le

/-- When the reference length is the soft scattering length, its rescaled
coefficient equals the dilute parameter exactly. -/
theorem BoundedRepulsion.rescaled_sharpScatteringLength_eq (v : BoundedRepulsion)
    (ha : 0 < v.scatteringLength) (u : ℝ) :
    (u / v.scatteringLength) * v.scatteringLength = u :=
  div_mul_cancel₀ u ha.ne'

/-- The comparison coefficient is the geometric relative scattering
length times the dilute parameter and is bounded above by it. -/
theorem boundedStepRepulsion_sharpScatteringLength {a a₀ M u : ℝ}
    (ha₀ : 0 < a₀) (hM : 0 < M) (ha₀a : a₀ < a) (hu : 0 < u) :
    (u / a) * (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength =
      (boundedBarrierScatteringLength a₀ M / a) * u ∧
      0 ≤ (u / a) * (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength ∧
      (u / a) * (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength < u := by
  let v := boundedStepRepulsion a₀ M ha₀ hM
  have ha := ha₀.trans ha₀a
  have hs := div_pos hu ha
  have hv := v.scatteringLength_nonneg_lt_range
  have hv' : v.scatteringLength < a := hv.2.trans ha₀a
  refine ⟨?_, mul_nonneg hs.le hv.1, ?_⟩
  · rw [boundedStepRepulsion_scatteringLength ha₀ hM]
    ring
  · exact (mul_lt_mul_of_pos_left hv' hs).trans_eq (div_mul_cancel₀ u ha.ne')

end
end BoseEinstein

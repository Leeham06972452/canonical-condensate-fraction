import BoseEinstein.BoundedRepulsionScattering
import BoseEinstein.LocalCubeFreeze
import BoseEinstein.LocalCubeGradientBound

/-!
# The physical radial repulsion in local Cartesian coordinates
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

theorem BoundedRepulsion.radialValue_nonnegative (v : BoundedRepulsion) :
    ∀ r, 0 ≤ v.radialValue r :=
  fun _ ↦ v.nonnegative _

theorem BoundedRepulsion.radialValue_norm_bounded (v : BoundedRepulsion) :
    ∃ M : ℝ, ∀ r, ‖v.radialValue r‖ ≤ M := by
  obtain ⟨M, hM⟩ := v.bounded
  refine ⟨M, fun r ↦ ?_⟩
  rw [Real.norm_of_nonneg (v.radialValue_nonnegative r)]
  exact hM _

theorem BoundedRepulsion.integrable_cartesian_radialValue (v : BoundedRepulsion) :
    Integrable (fun x : Fin 3 → ℝ ↦ v.radialValue (positionDisplacementNorm x)) := by
  obtain ⟨M, hM⟩ := v.radialValue_norm_bounded
  exact integrable_radialProfile_of_bounded v.radialValue v.measurable_radialValue hM
    (fun _ h ↦ v.radialValue_eq_zero_of_range_lt h)

/-- The Cartesian profile has the physical total mass, which is positive
by the nonzero positive-measure support assumption on the repulsion. -/
theorem BoundedRepulsion.integral_cartesian_radialValue_pos (v : BoundedRepulsion) :
    0 < ∫ x : Fin 3 → ℝ, v.radialValue (positionDisplacementNorm x) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let F (x : Fin 3 → ℝ) := v.radialValue (positionDisplacementNorm x)
  have hE : MeasurePreserving e (volume : Measure Position) volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hx (x : Position) : F (e x) = v.value x := by
    change v.radialValue (positionDisplacementNorm (WithLp.ofLp x)) = _
    rw [← positionNorm_eq_displacement, v.radialValue_norm]
  have hF : Integrable F := v.integrable_cartesian_radialValue
  have hV : Integrable v.value := by
    have h := hE.integrable_comp_of_integrable hF
    change Integrable (fun x : Position ↦ F (e x)) at h
    simpa only [hx] using h
  have hSupp : Function.support v.value = {x : Position | 0 < v.value x} := by
    ext x
    change v.value x ≠ 0 ↔ 0 < v.value x
    exact ⟨fun h ↦ (v.nonnegative x).lt_of_ne (Ne.symm h), fun h ↦ ne_of_gt h⟩
  have hP : 0 < ∫ x : Position, v.value x :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ v.nonnegative x) hV).2 (hSupp ▸ v.nonzero_measure)
  have hInt := hE.integral_comp' F
  simp only [hx] at hInt
  exact hInt ▸ hP

end
end BoseEinstein

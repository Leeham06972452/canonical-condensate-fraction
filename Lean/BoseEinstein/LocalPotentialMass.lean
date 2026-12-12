import BoseEinstein.LocalPotentialOctant
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lower bound on the potential mass around a partner in a cube
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At least one orthant of a radial interaction fits inside the cube
around each partner. -/
theorem lintegral_radialPotential_le_eight_cube (o y : Fin 3 → ℝ) {l R : ℝ}
    (hy : ∀ j, o j ≤ y j ∧ y j ≤ o j + l) (hR : R ≤ l / 2)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hSupp : ∀ r, R < r → f r = 0) :
    (∫⁻ z, f (positionDisplacementNorm z)) ≤
      8 * ∫⁻ x in (Set.univ.pi (fun j ↦ Icc (o j) (o j + l))), f (positionDisplacementNorm (x - y)) := by
  classical
  let s (j : Fin 3) := decide (y j ≤ o j + l / 2)
  let A := positionOrthant s
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun j ↦ Icc (o j) (o j + l))
  let F (z : Fin 3 → ℝ) := f (positionDisplacementNorm z)
  let G (x : Fin 3 → ℝ) := F (x - y)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)
  have hG : Measurable G := (hf.comp continuous_positionDisplacementNorm.measurable).comp
    (measurable_id.sub measurable_const)
  have hI : (∫⁻ z in A, F z) ≤ ∫⁻ x in Q, G x := by
    have hShift := (measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) y).lintegral_comp (hG.indicator hQ)
    change (∫⁻ z, Q.indicator G (z + y)) = ∫⁻ x, Q.indicator G x at hShift
    rw [← lintegral_indicator (measurableSet_positionOrthant s), ← lintegral_indicator hQ, ← hShift]
    refine lintegral_mono (fun z ↦ ?_)
    by_cases hz : z ∈ A
    · by_cases hSmall : positionDisplacementNorm z ≤ R
      · have hInside : z + y ∈ Q := by
          intro j _
          change z j + y j ∈ Icc (o j) (o j + l)
          rw [add_comm (z j) (y j)]
          exact inwardOrthant_add_mem_closedCube o y z hy hR hSmall hz j
        rw [indicator_of_mem hz, indicator_of_mem hInside]
        change F z ≤ F (z + y - y)
        rw [add_sub_cancel_right]
      · rw [indicator_of_mem hz]
        change f (positionDisplacementNorm z) ≤ _
        rw [hSupp _ (lt_of_not_ge hSmall)]
        exact bot_le
    · rw [indicator_of_notMem hz]
      exact bot_le
  change (∫⁻ z, F z) ≤ 8 * (∫⁻ x in Q, G x)
  rw [← lintegral_positionOrthant_radial s f hf]
  exact mul_le_mul_of_nonneg_left hI zero_le

/-- The corresponding estimate for the real integral of a nonnegative
potential. -/
theorem radialPotential_cube_mass_ge (o y : Fin 3 → ℝ) {l R : ℝ}
    (hy : ∀ j, o j ≤ y j ∧ y j ≤ o j + l) (hR : R ≤ l / 2)
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    (hSupp : ∀ r, R < r → f r = 0)
    (hInt : Integrable (fun z ↦ f (positionDisplacementNorm z))) :
    (∫ z, f (positionDisplacementNorm z)) / 8 ≤
      ∫ x in (Set.univ.pi (fun j ↦ Icc (o j) (o j + l))), f (positionDisplacementNorm (x - y)) := by
  let F (z : Fin 3 → ℝ) := f (positionDisplacementNorm z)
  let G (x : Fin 3 → ℝ) := F (x - y)
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun j ↦ Icc (o j) (o j + l))
  have hG : Integrable G := by
    have h := (measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) (-y)).integrable_comp_of_integrable hInt
    change Integrable (fun z ↦ F (z + -y)) at h
    simpa only [F, G, sub_eq_add_neg] using h
  have hL := lintegral_radialPotential_le_eight_cube o y hy hR
    (fun r ↦ ENNReal.ofReal (f r)) (ENNReal.measurable_ofReal.comp hf)
    (fun r hr ↦ by rw [hSupp r hr, ENNReal.ofReal_zero])
  change (∫⁻ z, ENNReal.ofReal (F z)) ≤ 8 * (∫⁻ x in Q, ENNReal.ofReal (G x)) at hL
  have hRight₀ : 0 ≤ ∫ x in Q, G x := integral_nonneg (fun x ↦ hf₀ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun z ↦ hf₀ _)),
    ← ofReal_integral_eq_lintegral_ofReal hG.integrableOn (Eventually.of_forall (fun x ↦ hf₀ _))] at hL
  have hRight : (8 : ℝ≥0∞) * ENNReal.ofReal (∫ x in Q, G x) =
      ENNReal.ofReal (8 * ∫ x in Q, G x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
  rw [hRight] at hL
  change (∫ z, F z) / 8 ≤ ∫ x in Q, G x
  exact (div_le_iff₀ (by norm_num)).2 (((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hRight₀)).1 hL).trans_eq (mul_comm _ _))

theorem positionDisplacementNorm_smul (u : ℝ) (z : Fin 3 → ℝ) (hu : 0 ≤ u) :
    positionDisplacementNorm (u • z) = u * positionDisplacementNorm z := by
  unfold positionDisplacementNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]

/-- Dilating a three-dimensional radial potential with the inverse-square
amplitude produces the linear total mass in the interaction scale. -/
theorem integral_localRadialPotential_dilation (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ z : Fin 3 → ℝ, (u ^ 2)⁻¹ * f (positionDisplacementNorm z / u)) =
      u * ∫ z : Fin 3 → ℝ, f (positionDisplacementNorm z) := by
  let F (z : Fin 3 → ℝ) := f (positionDisplacementNorm z)
  have h := Measure.integral_comp_inv_smul (volume : Measure (Fin 3 → ℝ)) F u
  have hDim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  rw [hDim, abs_of_pos (pow_pos hu 3), smul_eq_mul] at h
  have hArg (z : Fin 3 → ℝ) : f (positionDisplacementNorm z / u) = F (u⁻¹ • z) := by
    change f (positionDisplacementNorm z / u) = f (positionDisplacementNorm (u⁻¹ • z))
    rw [positionDisplacementNorm_smul _ _ (inv_nonneg.2 hu.le), div_eq_mul_inv, mul_comm]
  simp_rw [hArg]
  rw [integral_const_mul, h]
  field_simp [hu.ne']
  rfl

end
end BoseEinstein

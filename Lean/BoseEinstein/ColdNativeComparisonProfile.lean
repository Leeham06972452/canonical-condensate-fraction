import BoseEinstein.CanonicalPhysicalCountTail

/-! # Comparison potentials in units of the physical scattering length -/

namespace BoseEinstein

open MeasureTheory

noncomputable section

open private exists_densityDilation_countProfile from BoseEinstein.CanonicalPhysicalCountTail

/-- A single bounded comparison profile works for every density dilation
with the dilated scattering length as its length parameter. -/
theorem exists_boundedDensityDilation_scatteringLengthProfile (w : BoundedRepulsion) :
    ∃ (f : ℝ → ℝ) (M R₀ : ℝ), Measurable f ∧ (∀ r, 0 ≤ f r) ∧
      (∀ r, ‖f r‖ ≤ M) ∧ (∀ r, R₀ < r → f r = 0) ∧
      (0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ),
        let v := (Interaction.bounded w).densityDilation hρ
        LocalTorusComparisonProfile v f v.scatteringLength R₀ := by
  let v := Interaction.bounded w
  let a := v.scatteringLength
  have ha : 0 < a := v.scatteringLength_pos
  obtain ⟨p, B, R, hp, hp₀, hB, hR, hPos, hProfile⟩ := exists_densityDilation_countProfile v
  let f (r : ℝ) := a ^ 2 * p (a * r)
  have hf : Measurable f := measurable_const.mul (hp.comp (measurable_const.mul measurable_id))
  refine ⟨f, a ^ 2 * B, R / a, hf, fun r ↦ mul_nonneg (sq_nonneg _) (hp₀ _), ?_, ?_, ?_, ?_⟩
  · intro r
    change ‖a ^ 2 * p (a * r)‖ ≤ a ^ 2 * B
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)
  · intro r hr
    have h : R < a * r := by
      simpa only [mul_comm r a] using (div_lt_iff₀ ha).1 hr
    simp [f, hR _ h]
  · have hfEq (x : Fin 3 → ℝ) :
        f (positionDisplacementNorm x) = localScaledRadialPotential p a⁻¹ 0 x := by
      simp only [f, localScaledRadialPotential, sub_zero, inv_pow, inv_inv, div_inv_eq_mul]
      rw [mul_comm (positionDisplacementNorm x) a]
    simp_rw [hfEq]
    rw [integral_localScaledRadialPotential p (inv_pos.mpr ha) 0 hp]
    exact mul_pos (inv_pos.mpr ha) hPos
  · intro ρ hρ
    change LocalTorusComparisonProfile (v.densityDilation hρ) f (v.densityDilation hρ).scatteringLength (R / a)
    rw [v.scatteringLength_densityDilation hρ]
    let δ := ρ ^ (1 / 3 : ℝ)
    have hδ : 0 < δ := Real.rpow_pos_of_pos hρ _
    intro x
    have h := hProfile hρ x
    rw [h]
    change (δ ^ 2)⁻¹ * p (positionDisplacementNorm x / δ) =
      ((δ * a) ^ 2)⁻¹ * (a ^ 2 * p (a * (positionDisplacementNorm x / (δ * a))))
    rw [← mul_assoc, show ((δ * a) ^ 2)⁻¹ * a ^ 2 = (δ ^ 2)⁻¹ by field_simp [hδ.ne', ha.ne'],
      show a * (positionDisplacementNorm x / (δ * a)) = positionDisplacementNorm x / δ by
        field_simp [hδ.ne', ha.ne']]

end
end BoseEinstein

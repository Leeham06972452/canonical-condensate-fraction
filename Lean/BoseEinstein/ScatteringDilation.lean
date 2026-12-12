import BoseEinstein.BoundedRadialScatteringProfile

/-!
# Scaling of the radial scattering solution

Dilation of a repulsive potential multiplies its scattering length
by the dilation factor. The identity follows term by term in the
regular reduced-wave series.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- The wave equation potential after dilation of the spatial coordinate
by `s`. -/
def dilatedScatteringPotential (V : ℝ → ℝ) (s r : ℝ) : ℝ :=
  V (r / s) / s ^ 2

private theorem integral_dilatedScatteringPotential_mul (q G : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    (∫ t in 0..r, dilatedScatteringPotential q s t * (s * G (t / s))) =
      ∫ t in 0..(r / s), q t * G t := by
  calc
    _ = s⁻¹ * (∫ t in 0..r, q (t / s) * G (t / s)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      unfold dilatedScatteringPotential
      field_simp [hs]
    _ = _ := by
      rw [show (∫ t in 0..r, q (t / s) * G (t / s)) =
          s * (∫ t in 0..(r / s), q t * G t) from ?_]
      · rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      · have h := intervalIntegral.integral_comp_div (fun t ↦ q t * G t) (a := 0) (b := r) hs
        simpa only [zero_div, smul_eq_mul] using h

theorem scatteringReducedTerm_dilation (q : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (n : ℕ) (r : ℝ) :
    scatteringReducedTerm (dilatedScatteringPotential q s) n r =
      s * scatteringReducedTerm q n (r / s) := by
  induction n generalizing r with
  | zero =>
    change r = s * (r / s)
    field_simp [hs]
  | succ n ih =>
    simp only [scatteringReducedTerm, ih, integral_dilatedScatteringPotential_mul q _ hs]
    have h := intervalIntegral.integral_comp_div
      (fun t ↦ ∫ x in 0..t, q x * scatteringReducedTerm q n x) (a := 0) (b := r) hs
    simpa only [zero_div, smul_eq_mul] using h

theorem scatteringReducedSolution_dilation (q : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    scatteringReducedSolution (dilatedScatteringPotential q s) r =
      s * scatteringReducedSolution q (r / s) := by
  simp only [scatteringReducedSolution, scatteringReducedTerm_dilation q hs, tsum_mul_left]

theorem scatteringReducedPrimitive_dilation (q : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    scatteringReducedPrimitive (dilatedScatteringPotential q s) r =
      scatteringReducedPrimitive q (r / s) := by
  simp_rw [scatteringReducedPrimitive, scatteringReducedSolution_dilation q hs,
    integral_dilatedScatteringPotential_mul q _ hs]

/-- Exact scaling of the reduced scattering length of a radial potential. -/
theorem scatteringLengthOfReducedSolution_dilation (q : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (R₀ : ℝ) :
    scatteringLengthOfReducedSolution (dilatedScatteringPotential q s) (s * R₀) =
      s * scatteringLengthOfReducedSolution q R₀ := by
  simp only [scatteringLengthOfReducedSolution, scatteringReducedPrimitive_dilation q hs,
    scatteringReducedSolution_dilation q hs, mul_div_cancel_left₀ _ hs]
  ring

/-- The physical range and scattering length scale by the same factor. -/
theorem boundedRadialScatteringLength_dilation (V : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (R₀ : ℝ) :
    boundedRadialScatteringLength (dilatedScatteringPotential V s) (s * R₀) =
      s * boundedRadialScatteringLength V R₀ := by
  have h : scatteringReducedCoefficient (dilatedScatteringPotential V s) =
      dilatedScatteringPotential (scatteringReducedCoefficient V) s := by
    funext r
    simp only [scatteringReducedCoefficient, dilatedScatteringPotential]
    ring
  rw [boundedRadialScatteringLength, h, scatteringLengthOfReducedSolution_dilation _ hs]
  rfl

end
end BoseEinstein

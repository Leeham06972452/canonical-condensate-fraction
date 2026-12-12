import BoseEinstein.TorusHeatConvolution

/-!
# One-body density estimates from two removed bridge halves

Each free half-bridge integrates to one. The bound on the two-endpoint
kernel by the sum of its diagonal entries therefore leaves a one-body
convolution at each endpoint.
-/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal

/-- Integrating the sum of diagonal densities over two normalized endpoints
leaves the two individual averages. The factor from the field on the two
half-bridges may be taken outside both integrals. -/
theorem sparseField_lintegral_endpointPair_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (left right density : X → ℝ≥0∞) (pair : X → X → ℝ≥0∞)
    (hLeft : Measurable left) (hRight : Measurable right) (hDensity : Measurable density)
    (hLeftMass : ∫⁻ y, left y ∂μ = 1) (hRightMass : ∫⁻ z, right z ∂μ = 1)
    (factor : ℝ≥0∞)
    (hPair : ∀ y z, pair y z ≤ factor * left y * (density y + density z) * right z) :
    (∫⁻ y, ∫⁻ z, pair y z ∂μ ∂μ) ≤ factor *
      ((∫⁻ y, left y * density y ∂μ) + (∫⁻ z, right z * density z ∂μ)) := by
  let rightAverage := ∫⁻ z, right z * density z ∂μ
  have hLD : Measurable (fun y ↦ left y * density y) := hLeft.mul hDensity
  have hRD : Measurable (fun z ↦ right z * density z) := hRight.mul hDensity
  have hInner (y : X) :
      (∫⁻ z, factor * left y * (density y + density z) * right z ∂μ) =
        factor * (left y * density y) + factor * left y * rightAverage := by
    calc
      _ = ∫⁻ z, (factor * (left y * density y)) * right z +
          (factor * left y) * (right z * density z) ∂μ := by
        apply lintegral_congr
        intro z
        simp only [mul_add, add_mul]
        ac_rfl
      _ = _ := by
        rw [lintegral_add_left (hRight.const_mul _) _,
          lintegral_const_mul _ hRight, lintegral_const_mul _ hRD,
          hRightMass, mul_one]
  calc
    _ ≤ ∫⁻ y, ∫⁻ z, factor * left y * (density y + density z) * right z ∂μ ∂μ :=
      lintegral_mono fun y ↦ lintegral_mono (hPair y)
    _ = ∫⁻ y, factor * (left y * density y) + factor * left y * rightAverage ∂μ :=
      lintegral_congr hInner
    _ = _ := by
      rw [lintegral_add_left (hLD.const_mul _) _]
      rw [lintegral_const_mul _ hLD]
      have hR : (∫⁻ y, factor * left y * rightAverage ∂μ) = factor * rightAverage := by
        simp only [mul_assoc, lintegral_const_mul _ (hLeft.mul_const _),
          lintegral_mul_const _ hLeft, hLeftMass, one_mul]
      rw [hR, ← mul_add]

set_option maxHeartbeats 500000 in
/-- The pair estimate for the free heat kernels at the two sides of the root.
This uses normalization of the physical torus heat kernel in both variables. -/
theorem sparseField_lintegral_freeHeatEndpointPair_le (L : SideLength) {l : ℝ}
    (hl : 0 < l) (x : Torus L) (density : Torus L → ℝ≥0∞)
    (hDensity : Measurable density) (pair : Torus L → Torus L → ℝ≥0∞)
    (factor : ℝ≥0∞)
    (hPair : ∀ y z,
      pair y z ≤ factor * freeTorusHeatKernel L l y x *
        (density y + density z) * freeTorusHeatKernel L l x z) :
    (∫⁻ y : Torus L, ∫⁻ z : Torus L, pair y z) ≤
      (2 * factor) * ∫⁻ y : Torus L, freeTorusHeatKernel L l x y * density y := by
  let g : Torus L → ℝ≥0∞ := freeTorusHeatKernel L l x
  have hIn : Measurable (fun y : Torus L ↦ (x, y)) := measurable_const.prodMk measurable_id
  have hg : Measurable g := by
    have h := (measurable_freeTorusHeatKernel L l).comp hIn
    simpa only [g, Function.comp_def] using h
  have hMass : ∫⁻ y : Torus L, g y = 1 := lintegral_freeTorusHeatKernel_right L hl x
  have hPair' (y z : Torus L) : pair y z ≤ factor * g y * (density y + density z) * g z := by
    simpa only [g, freeTorusHeatKernel_symm L l y x] using hPair y z
  let avg : ℝ≥0∞ := ∫⁻ y : Torus L, g y * density y
  change (∫⁻ y : Torus L, ∫⁻ z : Torus L, pair y z) ≤ (2 * factor) * avg
  calc
    _ ≤ factor * (avg + avg) := sparseField_lintegral_endpointPair_le
      (volume : Measure (Torus L)) g g density pair hg hg hDensity hMass hMass factor hPair'
    _ = _ := by rw [← two_mul, ← mul_assoc, mul_comm factor 2]

end BoseEinstein

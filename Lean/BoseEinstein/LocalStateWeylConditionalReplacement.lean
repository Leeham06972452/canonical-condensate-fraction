import BoseEinstein.LocalStateWeylSpatialAverage
import BoseEinstein.LocalStateWeylThermalReference
import BoseEinstein.LocalStateIdentificationGaussianTransfer

/-!
# Conditional Gaussian replacement for the physical Weyl probe
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

noncomputable section

/-- The spatially averaged physical test with its annular upper modes. -/
def physicalWeylSpatialAverage {I : Type*} [Fintype I] (L : SideLength) (r R : ℝ)
    (lo : I → Mode) (f : Position → ℂ) :
    EuclideanSpace ℂ I × EuclideanSpace ℂ (thermalAnnulusModes L r R) → ℂ :=
  weylSpatialAverage lo Subtype.val (fun k ↦ weylProbeCoefficient L f (lo k))
    (fun k ↦ weylProbeCoefficient L f k)

private theorem complex_re_lipschitz : LipschitzWith 1 Complex.re := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private theorem complex_im_lipschitz : LipschitzWith 1 Complex.im := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-- The entropic replacement estimate for the spatially averaged physical
probe has a Lipschitz factor proportional to the inverse square root of
the box volume, uniformly over the number of measured modes. -/
theorem norm_integral_sub_le_physicalWeyl_gaussian {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : SideLength) (r R : ℝ) (lo : I → Mode) (f : Position → ℂ)
    (μ ν : Measure (EuclideanSpace ℂ I)) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel (EuclideanSpace ℂ I) (EuclideanSpace ℂ (thermalAnnulusModes L r R))) [IsMarkovKernel κ]
    (A : E →L[ℝ] EuclideanSpace ℂ (thermalAnnulusModes L r R)) {s : ℝ} (hs : 0 < s) (hA : ‖A‖ ≤ s)
    (hKL : klDiv (μ ⊗ₘ κ) (ν.prod ((stdGaussian E).map A)) ≠ ⊤) :
    ‖(∫ z, physicalWeylSpatialAverage L r R lo f z ∂(μ ⊗ₘ κ)) -
      (∫ z, physicalWeylSpatialAverage L r R lo f z ∂(μ.prod ((stdGaussian E).map A)))‖ ≤
      4 * Real.sqrt (Real.pi ^ 2 *
        (2 * ((1 + ∫ x, ‖f x‖) / Real.sqrt (L.val ^ 3)) * s) ^ 2 / 8 *
        (klDiv (μ ⊗ₘ κ) (ν.prod ((stdGaussian E).map A))).toReal) := by
  let B := (1 + ∫ x, ‖f x‖) / Real.sqrt (L.val ^ 3)
  let C : ℝ≥0 := B.toNNReal
  have hNorm : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hV : 0 < Real.sqrt (L.val ^ 3) := Real.sqrt_pos.mpr (pow_pos L.property _)
  have hB : 0 < B := div_pos (by linarith) hV
  have hC : (C : ℝ) = B := Real.coe_toNNReal B hB.le
  have hLip (z : EuclideanSpace ℂ I) : LipschitzWith (2 * C)
      (fun w ↦ physicalWeylSpatialAverage L r R lo f (z, w)) := by
    apply lipschitzWith_weylSpatialAverage_upper lo Subtype.val Subtype.val_injective
    intro k
    refine (norm_weylProbeCoefficient_le L f k).trans ?_
    rw [hC, show B = (Real.sqrt (L.val ^ 3))⁻¹ * (1 + ∫ x, ‖f x‖) by
      dsimp only [B]; rw [div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (inv_nonneg.mpr hV.le)
  have hRe (z : EuclideanSpace ℂ I) : LipschitzWith (2 * C)
      (fun w ↦ (physicalWeylSpatialAverage L r R lo f (z, w)).re) := by
    simpa only [one_mul, Function.comp_def] using complex_re_lipschitz.comp (hLip z)
  have hIm (z : EuclideanSpace ℂ I) : LipschitzWith (2 * C)
      (fun w ↦ (physicalWeylSpatialAverage L r R lo f (z, w)).im) := by
    simpa only [one_mul, Function.comp_def] using complex_im_lipschitz.comp (hLip z)
  have hp : 0 < 2 * C := by
    exact_mod_cast (show (0 : ℝ) < 2 * (C : ℝ) from hC.symm ▸ mul_pos (by norm_num) hB)
  have h := norm_integral_sub_le_replace_conditional_gaussian μ ν κ A
    (f := physicalWeylSpatialAverage L r R lo f) (M := 1)
    (measurable_weylSpatialAverage lo Subtype.val _ _)
    (norm_weylSpatialAverage_le lo Subtype.val _ _) hs hA hp hRe hIm hKL
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, hC, B] using h

end
end BoseEinstein

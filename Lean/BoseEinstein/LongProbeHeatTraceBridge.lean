import BoseEinstein.RescaledIdealHeatSeries
import BoseEinstein.TorusHeatConvolution

/-! Identification of the physical return kernel and the ideal heat trace. -/

namespace BoseEinstein

open ProbabilityTheory
open scoped ENNReal NNReal

open private heatTheta summable_heatTheta from BoseEinstein.RescaledIdealHeatTrace

noncomputable section

/-- At zero displacement the physical torus heat kernel is the rescaled
ideal heat trace density with the time conversion used by the path law. -/
theorem freeTorusHeatKernel_zero_eq_rescaledHeatTraceDensity (L : SideLength) {t : ℝ}
    (ht : 0 < t) :
    (freeTorusHeatKernel L (t / (4 * Real.pi)) 0 0).toReal = rescaledHeatTraceDensity L t := by
  let a := L.val ^ 2 / t
  let C := (Real.sqrt t)⁻¹
  let f (n : ℤ) := Real.exp (-Real.pi * a * (n : ℝ) ^ 2)
  have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
  have ha : 0 < a := div_pos (pow_pos L.property _) ht
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs : Summable f := summable_heatTheta ha
  have hf (n : ℤ) : 0 ≤ f n := Real.exp_nonneg _
  have hTerm (n : ℤ) : gaussianPDF 0 (2 * (t / (4 * Real.pi))).toNNReal (0 + (n : ℝ) * L.val) =
      ENNReal.ofReal (C * f n) := by
    change ENNReal.ofReal (gaussianPDFReal 0 (2 * (t / (4 * Real.pi))).toNNReal
      (0 + (n : ℝ) * L.val)) = _
    rw [gaussianPDFReal_eq_euclideanHeatDensity (div_nonneg ht.le hπ.le), zero_add]
    simp only [euclideanHeatDensity, C, f, a]
    have hTime : 4 * Real.pi * (t / (4 * Real.pi)) = t := by field_simp
    rw [hTime]
    congr 3
    field_simp [ht.ne', Real.pi_ne_zero]
  have hWrap : wrappedGaussianPDF L (2 * (t / (4 * Real.pi))).toNNReal 0 =
      ENNReal.ofReal (C * heatTheta a) := by
    rw [← AddCircle.coe_zero, wrappedGaussianPDF_coe]
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC (hf n)) (hs.mul_left C), tsum_mul_left]
    rfl
  rw [freeTorusHeatKernel]
  simp only [Pi.zero_apply, sub_zero, hWrap, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTheta : 0 ≤ heatTheta a := tsum_nonneg hf
  rw [← ENNReal.ofReal_pow (mul_nonneg hC hTheta),
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hC hTheta) _),
    rescaledHeatTraceDensity_images L ht, mul_pow]
  congr 1
  dsimp only [C]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_mul_natCast ht.le]
  norm_num

/-- The ideal massive spectral pressure is the sum of the physical cycle
return densities with a factor `exp(-mass * k) / k` per cycle. -/
theorem massiveIdealLogPartition_div_volume_eq_physicalCycleSeries (L : SideLength) {β mass : ℝ}
    (hβ : 0 < β) (hMass : 0 < mass) :
    massiveIdealLogPartition L β (mass / β) / L.val ^ 3 =
      ∑' n : ℕ, Real.exp (-(mass * ((n : ℝ) + 1))) / ((n : ℝ) + 1) *
        (freeTorusHeatKernel L ((((n : ℝ) + 1) * β) / (4 * Real.pi)) 0 0).toReal := by
  rw [massiveIdealLogPartition_div_volume_eq_heatSeries L hβ (div_pos hMass hβ)]
  apply tsum_congr
  intro n
  rw [freeTorusHeatKernel_zero_eq_rescaledHeatTraceDensity L (by positivity)]
  unfold massiveCycleWeight rescaledCycleTime
  have hExp : -(((n : ℝ) + 1) * β) * (mass / β) = -(mass * ((n : ℝ) + 1)) := by
    field_simp [hβ.ne']
  rw [hExp]
  ring

end
end BoseEinstein



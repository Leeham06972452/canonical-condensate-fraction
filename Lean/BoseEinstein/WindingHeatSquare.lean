import BoseEinstein.EuclideanHeatConvolution
import BoseEinstein.EndpointKernel

/-!
# Unfolding one edge and composing Euclidean configuration kernels

The sum over independent integer winding variables unfolds the
endpoint at each labelled coordinate. The resulting Euclidean
heat densities compose coordinate by coordinate.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 450000 in
/-- With a start configuration fixed, all lifts of the end configuration
integrate against ordinary Euclidean volume. -/
theorem lintegral_sum_windingDisplacement_eq (b : Box) (X : Configuration b)
    {F : ConfigurationDisplacement b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Y : Configuration b, ∑' n : Direction b → ℤ, F (windingDisplacement b (X, Y) n)) =
      ∫⁻ z, F z := by
  let π (Y : Configuration b) := configurationFlat b (Y - X)
  have hπ : MeasurePreserving π volume volume :=
    (configurationFlat_preserving b).comp (measurePreserving_configuration_sub b X)
  let G (n : Direction b → ℤ) (y : Direction b → AddCircle b.side.val) :=
    F (fun j ↦ liftedCoordinate b.side (y j) + (n j : ℝ) * b.side.val)
  have hG (n : Direction b → ℤ) : Measurable (G n) :=
    hF.comp (measurable_pi_iff.mpr (fun i ↦
      ((measurable_liftedCoordinate b.side).comp (measurable_pi_apply i)).add measurable_const))
  let H (n : Direction b → ℤ) (Y : Configuration b) := F (windingDisplacement b (X, Y) n)
  have hH (n : Direction b → ℤ) : Measurable (H n) := (hG n).comp hπ.measurable
  calc
    _ = ∑' n, ∫⁻ Y : Configuration b, H n Y := lintegral_tsum (fun n ↦ (hH n).aemeasurable)
    _ = ∑' n, ∫⁻ y : Direction b → AddCircle b.side.val, G n y :=
      tsum_congr (fun n ↦ hπ.lintegral_comp (hG n))
    _ = _ := (lintegral_eq_tsum_winding_pi b.side hF).symm

theorem displacementPDF_neg (b : Box) (t : ℝ) (z : ConfigurationDisplacement b) :
    displacementPDF b t (-z) = displacementPDF b t z := by
  unfold displacementPDF
  refine Finset.prod_congr rfl (fun j _ ↦ ?_)
  change ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (-z j)) =
    ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (z j))
  simp only [gaussianPDFReal, sub_zero, neg_sq]

/-- Composition of the Euclidean heat kernels in the labelled displacement coordinates. -/
theorem lintegral_displacementPDF_convolution (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ConfigurationDisplacement b) :
    (∫⁻ z : ConfigurationDisplacement b, displacementPDF b s z * displacementPDF b t (x - z)) =
      displacementPDF b (s + t) x := by
  let G (j : Direction b) (w : ℝ) := gaussianPDF 0 (2 * s).toNNReal w *
    gaussianPDF 0 (2 * t).toNNReal (x j - w)
  have hG (j : Direction b) : Measurable (G j) := (measurable_gaussianPDF 0 _).mul
    ((measurable_gaussianPDF 0 _).comp (measurable_const.sub measurable_id))
  calc
    _ = ∫⁻ z : ConfigurationDisplacement b, ∏ j, G j (z j)
        ∂Measure.pi (fun _ : Direction b ↦ (volume : Measure ℝ)) := by
      apply lintegral_congr
      intro z
      exact (Finset.prod_mul_distrib ..).symm
    _ = ∏ j : Direction b, ∫⁻ w, G j w := lintegral_fintype_prod_ennreal (fun _ ↦ volume) G hG
    _ = _ := Finset.prod_congr rfl (fun j _ ↦ lintegral_gaussianPDF_heat_convolution hs ht (x j))

/-- The unfolded square of a half-period displacement density gives the full-period return density. -/
theorem lintegral_displacementPDF_square (b : Box) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : ConfigurationDisplacement b, displacementPDF b t z * displacementPDF b t z) =
      displacementPDF b (t + t) 0 := by
  simpa only [zero_sub, displacementPDF_neg] using lintegral_displacementPDF_convolution b ht ht 0

end
end BoseEinstein

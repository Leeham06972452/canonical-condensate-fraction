import BoseEinstein.EndpointKernel
import BoseEinstein.Fourier

/-!
# The free endpoint density and its normalization

For free bridges the average path weight is one. The remaining winding
sum factors into the single-particle torus heat kernels, each of which
integrates to one at either endpoint.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere
open scoped ENNReal NNReal

noncomputable section

/-- The free torus heat kernel in physical units, with respect to volume. -/
def freeTorusHeatKernel (L : SideLength) (t : ℝ) (x y : Torus L) : ℝ≥0∞ :=
  ∏ j : Fin 3, wrappedGaussianPDF L (2 * t).toNNReal (y j - x j)

theorem measurable_freeTorusHeatKernel (L : SideLength) (t : ℝ) :
    Measurable (fun p : Torus L × Torus L ↦ freeTorusHeatKernel L t p.1 p.2) :=
  Finset.measurable_fun_prod _ (fun j _ ↦ (measurable_wrappedGaussianPDF L (2 * t).toNNReal).comp
    (((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp measurable_fst)))

theorem freeTorusHeatKernel_ne_top (L : SideLength) {t : ℝ} (ht : 0 < t) (x y : Torus L) :
    freeTorusHeatKernel L t x y ≠ ∞ := by
  obtain ⟨C, _, hC⟩ := wrappedGaussianPDF_bounded L (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * t))
  exact (lt_of_le_of_lt (Finset.prod_le_prod (fun j _ ↦ hC (y j - x j)))
    (ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_ne_top.lt_top))).ne

theorem bridgeEndpointKernel_const_one_eq_prod (b : Box) (t : ℝ) (p : LabelledEndpoints b) :
    bridgeEndpointKernel b t (fun _ ↦ 1) p =
      ∏ i : Fin b.particles, freeTorusHeatKernel b.side t (p.1 i) (p.2 i) := by
  have h (z : ConfigurationDisplacement b) : bridgeWeightAverage b t (fun _ ↦ 1) p.1 z = 1 := by
    simp [bridgeWeightAverage]
  unfold bridgeEndpointKernel
  simp_rw [h, mul_one]
  have hF := tsum_fintype_prod_ennreal
    (fun i : Direction b ↦ fun n : ℤ ↦ gaussianPDF 0 (2 * t).toNNReal
      (liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (n : ℝ) * b.side.val))
    (fun _ ↦ measurable_of_countable _)
  change (∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n)) =
    ∏ i : Fin b.particles, freeTorusHeatKernel b.side t (p.1 i) (p.2 i)
  exact hF.trans (Fintype.prod_prod_type (fun i : Direction b ↦
    wrappedGaussianPDF b.side (2 * t).toNNReal (configurationFlat b (p.2 - p.1) i)))

theorem lintegral_wrappedGaussianPDF (L : SideLength) {v : ℝ≥0} (hv : 0 < v) :
    ∫⁻ y : AddCircle L.val, wrappedGaussianPDF L v y = 1 := by
  have h := congrArg (fun μ : Measure (AddCircle L.val) ↦ μ univ)
    (map_gaussianReal_torusCoordinate L hv)
  rw [Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

theorem circleVolume_isAddHaarMeasure (L : SideLength) :
    (volume : Measure (AddCircle L.val)).IsAddHaarMeasure := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact Measure.IsAddHaarMeasure.smul AddCircle.haarAddCircle
    (ENNReal.ofReal_pos.mpr L.property).ne' ENNReal.ofReal_ne_top

theorem lintegral_freeTorusHeatKernel_right (L : SideLength) {t : ℝ} (ht : 0 < t) (x : Torus L) :
    ∫⁻ y : Torus L, freeTorusHeatKernel L t x y = 1 := by
  let v := (2 * t).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  let _ := circleVolume_isAddHaarMeasure L
  let μ := (volume : Measure (AddCircle L.val))
  let _ : μ.IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let F (j : Fin 3) (y : AddCircle L.val) := wrappedGaussianPDF L v (y - x j)
  have hF (j : Fin 3) : Measurable (F j) :=
    (measurable_wrappedGaussianPDF L v).comp (measurable_id.sub measurable_const)
  change ∫⁻ y : Torus L, ∏ j : Fin 3, F j (y j) ∂Measure.pi (fun _ ↦ μ) = 1
  rw [lintegral_fintype_prod_ennreal (fun _ ↦ μ) F hF]
  refine Finset.prod_eq_one (fun j _ ↦ ?_)
  have hmap : μ.map (fun y ↦ y - x j) = μ := by
    simpa only [sub_eq_add_neg] using map_add_right_eq_self μ (-(x j))
  calc
    _ = ∫⁻ y, wrappedGaussianPDF L v y ∂μ.map (fun y ↦ y - x j) :=
      (lintegral_map (measurable_wrappedGaussianPDF L v) (measurable_id.sub measurable_const)).symm
    _ = 1 := by
      rw [hmap]
      exact lintegral_wrappedGaussianPDF L hv

theorem lintegral_freeTorusHeatKernel_left (L : SideLength) {t : ℝ} (ht : 0 < t) (y : Torus L) :
    ∫⁻ x : Torus L, freeTorusHeatKernel L t x y = 1 := by
  let v := (2 * t).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  let _ := circleVolume_isAddHaarMeasure L
  let μ := (volume : Measure (AddCircle L.val))
  let F (j : Fin 3) (x : AddCircle L.val) := wrappedGaussianPDF L v (y j - x)
  have hF (j : Fin 3) : Measurable (F j) :=
    (measurable_wrappedGaussianPDF L v).comp (measurable_const.sub measurable_id)
  change ∫⁻ x : Torus L, ∏ j : Fin 3, F j (x j) ∂Measure.pi (fun _ ↦ μ) = 1
  rw [lintegral_fintype_prod_ennreal (fun _ ↦ μ) F hF]
  refine Finset.prod_eq_one (fun j _ ↦ ?_)
  have hmap := (Measure.measurePreserving_sub_left μ (y j)).map_eq
  calc
    _ = ∫⁻ x, wrappedGaussianPDF L v x ∂μ.map (fun x ↦ y j - x) :=
      (lintegral_map (measurable_wrappedGaussianPDF L v) (measurable_const.sub measurable_id)).symm
    _ = 1 := by
      rw [hmap]
      exact lintegral_wrappedGaussianPDF L hv

end
end BoseEinstein

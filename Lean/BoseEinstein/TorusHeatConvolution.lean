import BoseEinstein.EuclideanHeatConvolution
import BoseEinstein.FreeEndpointKernel

/-!
# Pointwise composition of the free torus kernels

The winding sum is independent of the chosen real lift. Unfolding one
step and using the Euclidean convolution then gives the exact torus
convolution at every pair of endpoints.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

theorem wrappedGaussianPDF_coe (L : SideLength) (v : ℝ≥0) (w : ℝ) :
    wrappedGaussianPDF L v (w : AddCircle L.val) = ∑' n : ℤ, gaussianPDF 0 v (w + (n : ℝ) * L.val) := by
  let x := liftedCoordinate L (w : AddCircle L.val)
  have hx : (x : AddCircle L.val) = (w : AddCircle L.val) :=
    (AddCircle.equivIco L.val 0).symm_apply_apply _
  have hzero : ((w - x : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := L.val) (x := w - x)).mp hzero
  have hw : w = x + (k : ℝ) * L.val := by
    rw [zsmul_eq_mul] at hk
    linarith
  let E : ℤ ≃ ℤ :=
    { toFun := fun n ↦ n + k
      invFun := fun n ↦ n - k
      left_inv := fun n ↦ add_sub_cancel_right n k
      right_inv := fun n ↦ sub_add_cancel n k }
  let f (n : ℤ) := gaussianPDF 0 v (x + (n : ℝ) * L.val)
  change (∑' n, f n) = _
  calc
    _ = ∑' n, f (E n) := (E.tsum_eq f).symm
    _ = _ := by
      apply tsum_congr
      intro n
      dsimp only [f, E, Equiv.coe_fn_mk]
      rw [Int.cast_add]
      congr 1
      linarith

private theorem gaussianPDF_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDF 0 v (-x) = gaussianPDF 0 v x := by
  change ENNReal.ofReal (gaussianPDFReal 0 v (-x)) = ENNReal.ofReal (gaussianPDFReal 0 v x)
  simp only [gaussianPDFReal, sub_zero, neg_sq]

theorem wrappedGaussianPDF_neg (L : SideLength) (v : ℝ≥0) (z : AddCircle L.val) :
    wrappedGaussianPDF L v (-z) = wrappedGaussianPDF L v z := by
  let w := liftedCoordinate L z
  have hw : (w : AddCircle L.val) = z := (AddCircle.equivIco L.val 0).symm_apply_apply z
  rw [← hw, ← AddCircle.coe_neg, wrappedGaussianPDF_coe, wrappedGaussianPDF_coe]
  let f (n : ℤ) := gaussianPDF 0 v (w + (n : ℝ) * L.val)
  calc
    _ = ∑' n : ℤ, f (-n) := by
      apply tsum_congr
      intro n
      dsimp only [f]
      rw [Int.cast_neg, ← gaussianPDF_zero_neg v (w + -(n : ℝ) * L.val)]
      congr 1
      ring
    _ = _ := (Equiv.neg ℤ).tsum_eq f

set_option maxHeartbeats 450000 in
theorem lintegral_wrappedGaussianPDF_convolution (L : SideLength) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (z : AddCircle L.val) :
    (∫⁻ y, wrappedGaussianPDF L (2 * s).toNNReal y * wrappedGaussianPDF L (2 * t).toNNReal (z - y)) =
      wrappedGaussianPDF L (2 * (s + t)).toNNReal z := by
  let v₁ := (2 * s).toNNReal
  let v₂ := (2 * t).toNNReal
  let ψ (y : AddCircle L.val) := wrappedGaussianPDF L v₂ (z - y)
  let G (u : ℝ) := gaussianPDF 0 v₁ u
  let w := liftedCoordinate L z
  have hw : (w : AddCircle L.val) = z := (AddCircle.equivIco L.val 0).symm_apply_apply z
  have h₁ : 0 < v₁ := Real.toNNReal_pos.mpr (by positivity : 0 < 2 * s)
  have hψ : Measurable ψ := (measurable_wrappedGaussianPDF L v₂).comp (measurable_const.sub measurable_id)
  let F (n : ℤ) (u : ℝ) := G u * gaussianPDF 0 v₂ (w + (n : ℝ) * L.val - u)
  have hF (n : ℤ) : Measurable (F n) :=
    (measurable_gaussianPDF 0 v₁).mul ((measurable_gaussianPDF 0 v₂).comp (measurable_const.sub measurable_id))
  calc
    _ = ∫⁻ y, ψ y ∂(volume : Measure (AddCircle L.val)).withDensity (wrappedGaussianPDF L v₁) :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_wrappedGaussianPDF L v₁) hψ).symm
    _ = ∫⁻ u : ℝ, G u * ψ (u : AddCircle L.val) := by
      rw [← map_gaussianReal_torusCoordinate L h₁, lintegral_map hψ AddCircle.measurable_mk',
        gaussianReal_of_var_ne_zero 0 h₁.ne']
      have h : Measurable (fun u : ℝ ↦ ψ (u : AddCircle L.val)) :=
        hψ.comp AddCircle.measurable_mk'
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v₁) h
    _ = ∫⁻ u : ℝ, ∑' n, F n u := by
      apply lintegral_congr
      intro u
      change G u * wrappedGaussianPDF L v₂ (z - (u : AddCircle L.val)) = _
      rw [← hw, ← AddCircle.coe_sub, wrappedGaussianPDF_coe, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [F]
      congr 2
      ring
    _ = ∑' n, ∫⁻ u : ℝ, F n u := lintegral_tsum (fun n ↦ (hF n).aemeasurable)
    _ = wrappedGaussianPDF L (2 * (s + t)).toNNReal z := by
      rw [← hw, wrappedGaussianPDF_coe]
      exact tsum_congr (fun n ↦ lintegral_gaussianPDF_heat_convolution hs ht (w + (n : ℝ) * L.val))


theorem freeTorusHeatKernel_symm (L : SideLength) (t : ℝ) (x y : Torus L) :
    freeTorusHeatKernel L t x y = freeTorusHeatKernel L t y x := by
  unfold freeTorusHeatKernel
  refine Finset.prod_congr rfl (fun j _ ↦ ?_)
  rw [← neg_sub, wrappedGaussianPDF_neg]

/-- The three-dimensional free torus heat kernels compose at all endpoints. -/
theorem lintegral_freeTorusHeatKernel_convolution (L : SideLength) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x z : Torus L) :
    (∫⁻ y : Torus L, freeTorusHeatKernel L s x y * freeTorusHeatKernel L t y z) =
      freeTorusHeatKernel L (s + t) x z := by
  let μ : Measure (AddCircle L.val) := volume
  let _ : μ.IsAddHaarMeasure := circleVolume_isAddHaarMeasure L
  let _ : μ.IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  let G (j : Fin 3) (w : AddCircle L.val) :=
    wrappedGaussianPDF L (2 * s).toNNReal (w - x j) *
      wrappedGaussianPDF L (2 * t).toNNReal (z j - w)
  have hG (j : Fin 3) : Measurable (G j) :=
    ((measurable_wrappedGaussianPDF L _).comp (measurable_id.sub measurable_const)).mul
      ((measurable_wrappedGaussianPDF L _).comp (measurable_const.sub measurable_id))
  calc
    _ = ∫⁻ y : Torus L, ∏ j : Fin 3, G j (y j) ∂Measure.pi (fun _ ↦ μ) := by
      apply lintegral_congr
      intro y
      exact (Finset.prod_mul_distrib ..).symm
    _ = ∏ j : Fin 3, ∫⁻ w, G j w ∂μ := lintegral_fintype_prod_ennreal (fun _ ↦ μ) G hG
    _ = _ := by
      refine Finset.prod_congr rfl (fun j _ ↦ ?_)
      let F (w : AddCircle L.val) := wrappedGaussianPDF L (2 * s).toNNReal w *
        wrappedGaussianPDF L (2 * t).toNNReal ((z j - x j) - w)
      have hF : Measurable F := (measurable_wrappedGaussianPDF L _).mul
        ((measurable_wrappedGaussianPDF L _).comp (measurable_const.sub measurable_id))
      have hMap : μ.map (fun w ↦ w - x j) = μ := by
        simpa only [sub_eq_add_neg] using map_add_right_eq_self μ (-(x j))
      change (∫⁻ w, G j w ∂μ) = wrappedGaussianPDF L _ (z j - x j)
      calc
        _ = ∫⁻ w, F (w - x j) ∂μ := by
          apply lintegral_congr
          intro w
          dsimp only [G, F]
          rw [sub_sub_sub_cancel_right]
        _ = ∫⁻ w, F w ∂μ := by
          have hSub : Measurable (fun w : AddCircle L.val ↦ w - x j) :=
            measurable_id.sub measurable_const
          rw [← lintegral_map hF hSub, hMap]
        _ = _ := lintegral_wrappedGaussianPDF_convolution L hs ht (z j - x j)

end
end BoseEinstein

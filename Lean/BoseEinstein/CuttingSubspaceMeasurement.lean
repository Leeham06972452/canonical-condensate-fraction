import BoseEinstein.CuttingProductMeasurement
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Product measurements in a closed wave subspace

If each right slice is in a closed wave space, integration against a
left wave stays in that space. Thus Parseval can use a basis of the
space that contains the slices.
-/

namespace BoseEinstein

open MeasureTheory Filter Function
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem integrable_cutProductIntegrand {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) (ψ : Lp ℂ 2 ν) :
    Integrable (fun a : X × Y ↦ conj (φ a.1) * (conj (ψ a.2) * f a)) (μ.prod ν) := by
  have hφ := ((Lp.memLp φ).integrable (by norm_num)).norm
  have hψ := ((Lp.memLp ψ).integrable (by norm_num)).norm
  have hB : Integrable (fun a : X × Y ↦ M * (‖φ a.1‖ * ‖ψ a.2‖)) (μ.prod ν) :=
    (hφ.mul_prod hψ).const_mul M
  have hΦ : Measurable (fun a : X × Y ↦ conj (φ a.1)) :=
    (continuous_star.measurable.comp (Lp.stronglyMeasurable φ).measurable).comp measurable_fst
  have hΨ : Measurable (fun a : X × Y ↦ conj (ψ a.2)) :=
    (continuous_star.measurable.comp (Lp.stronglyMeasurable ψ).measurable).comp measurable_snd
  apply hB.mono' (hΦ.mul (hΨ.mul hf)).aestronglyMeasurable
  apply Eventually.of_forall
  intro a
  change ‖conj (φ a.1) * (conj (ψ a.2) * f a)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, ← mul_assoc, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM a) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The same product coefficient is obtained in either order of the
factor integrations. -/
theorem cutProductCoefficient_swap {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) (ψ : Lp ℂ 2 ν) :
    cutProductCoefficient μ ν f φ ψ = cutProductCoefficient ν μ (f ∘ Prod.swap) ψ φ := by
  let G (x : X) (y : Y) := conj (φ x) * (conj (ψ y) * f (x, y))
  have hG : Integrable (uncurry G) (μ.prod ν) := integrable_cutProductIntegrand μ ν hf hM φ ψ
  calc
    _ = ∫ y, ∫ x, G x y ∂μ ∂ν := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change conj (ψ y) * (∫ x, conj (φ x) * f (x, y) ∂μ) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by dsimp only [G]; ring
    _ = ∫ x, ∫ y, G x y ∂ν ∂μ := (integral_integral_swap hG).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ integral_const_mul _ _

set_option maxHeartbeats 500000 in
/-- A partial inner product of a bounded wave belongs to any complete
submodule containing all its slices in that factor. -/
theorem cutSliceCoefficient_toLp_mem_submodule {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ)
    (W : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace W]
    (hSlice : ∀ x, ∃ z : W, z.val =ᵐ[ν] (fun y ↦ f (x, y))) :
    (memLp_cutSliceCoefficient μ ν hf hM φ).toLp (cutSliceCoefficient μ f φ) ∈ W := by
  let hg := memLp_cutSliceCoefficient μ ν hf hM φ
  let g := hg.toLp (cutSliceCoefficient μ f φ)
  rw [← Submodule.orthogonal_orthogonal W]
  apply (Wᗮ.mem_orthogonal g).2
  intro ψ hψ
  have hSliceIntegral (x : X) : (∫ y, conj (ψ y) * f (x, y) ∂ν) = 0 := by
    obtain ⟨z, hz⟩ := hSlice x
    have h := (W.mem_orthogonal' ψ).1 hψ z.val z.property
    rw [L2.inner_def] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [hz] with y hy
    rw [← hy]
    simp only [RCLike.inner_apply, mul_comm]
  calc
    ⟪ψ, g⟫_ℂ = cutProductCoefficient μ ν f φ ψ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with y hy
      change g y = cutSliceCoefficient μ f φ y at hy
      rw [hy]
      simp only [RCLike.inner_apply, mul_comm]
    _ = cutProductCoefficient ν μ (f ∘ Prod.swap) ψ φ := cutProductCoefficient_swap μ ν hf hM φ ψ
    _ = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun x ↦ by
        change conj (φ x) * (∫ y, conj (ψ y) * f (x, y) ∂ν) = 0
        rw [hSliceIntegral, mul_zero]

set_option maxHeartbeats 500000 in
/-- Parseval for the partial coefficients when the right basis spans the
closed subspace containing the right slices. -/
theorem cutProductCoefficient_right_hasSum_submodule {f : X × Y → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) (W : Submodule ℂ (Lp ℂ 2 ν))
    [CompleteSpace W] (hSlice : ∀ x, ∃ z : W, z.val =ᵐ[ν] (fun y ↦ f (x, y)))
    {J : Type*} (B : HilbertBasis J ℂ W) :
    HasSum (fun j ↦ ‖cutProductCoefficient μ ν f φ (B j).val‖ ^ 2)
      (∫ y, ‖cutSliceCoefficient μ f φ y‖ ^ 2 ∂ν) := by
  let c := cutSliceCoefficient μ f φ
  let hc := memLp_cutSliceCoefficient μ ν hf hM φ
  let g : W := ⟨hc.toLp c, cutSliceCoefficient_toLp_mem_submodule μ ν hf hM φ W hSlice⟩
  have h : HasSum (fun j ↦ ‖B.repr g j‖ ^ 2) (‖g‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr g)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hEq (j : J) : B.repr g j = cutProductCoefficient μ ν f φ (B j).val := by
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    change g.val y = c y at hy
    rw [hy]
    simp only [RCLike.inner_apply, mul_comm, c]
  have hNorm : ‖g‖ ^ 2 = ∫ y, ‖c y‖ ^ 2 ∂ν := norm_toLp_complex_sq hc
  simpa only [hEq, hNorm] using h

end
end BoseEinstein

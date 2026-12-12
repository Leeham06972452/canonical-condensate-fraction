import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Uniformly bounded effects on Hilbert direct sums
-/

namespace BoseEinstein

open scoped InnerProductSpace ENNReal

noncomputable section

variable {I : Type*} {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

omit [(i : I) → InnerProductSpace ℂ (H i)] in
theorem hilbertSum_hasSum_norm_sq (v : lp H 2) :
    HasSum (fun i ↦ ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

variable (T : ∀ i, H i →L[ℂ] H i) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C)

include hT in
private theorem hilbertSumEffect_bound (v : lp H 2) (i : I) : ‖T i (v i)‖ ≤ C * ‖v i‖ :=
  (T i).le_opNorm (v i) |>.trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))

include hT in
private theorem hilbertSumEffect_mem (v : lp H 2) : Memℓp (fun i ↦ T i (v i)) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine ((hilbertSum_hasSum_norm_sq v).summable.mul_left (C ^ 2)).of_nonneg_of_le (fun i ↦ sq_nonneg _) ?_
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hilbertSumEffect_bound T hT v i) 2

private def hilbertSumEffectLinear : lp H 2 →ₗ[ℂ] lp H 2 where
  toFun v := ⟨fun i ↦ T i (v i), hilbertSumEffect_mem T hT v⟩
  map_add' v w := by
    ext i
    change T i (v i + w i) = T i (v i) + T i (w i)
    exact map_add (T i) _ _
  map_smul' c v := by
    ext i
    change T i (c • v i) = c • T i (v i)
    exact map_smul (T i) c _

/-- Apply uniformly bounded sector effects separately in the Hilbert sum. -/
def hilbertSumEffect : lp H 2 →L[ℂ] lp H 2 :=
  (hilbertSumEffectLinear T hT).mkContinuous C (fun v ↦ by
    apply lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hC (norm_nonneg _))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
    rw [← (hilbertSum_hasSum_norm_sq v).tsum_eq, ← tsum_mul_left]
    exact (hilbertSum_hasSum_norm_sq (hilbertSumEffectLinear T hT v)).summable.tsum_le_tsum
      (fun i ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hilbertSumEffect_bound T hT v i) 2)
      ((hilbertSum_hasSum_norm_sq v).summable.mul_left (C ^ 2)))

@[simp] theorem hilbertSumEffect_apply (v : lp H 2) (i : I) :
    hilbertSumEffect T hC hT v i = T i (v i) := rfl

theorem norm_hilbertSumEffect_le : ‖hilbertSumEffect T hC hT‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem hilbertSumEffect_isSymmetric (hSymm : ∀ i, (T i).toLinearMap.IsSymmetric) :
    (hilbertSumEffect T hC hT).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪hilbertSumEffect T hC hT v, w⟫_ℂ = ⟪v, hilbertSumEffect T hC hT w⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr (fun i ↦ hSymm i (v i) (w i))

theorem hilbertSumEffect_inner_re (v : lp H 2) :
    (⟪v, hilbertSumEffect T hC hT v⟫_ℂ).re = ∑' i, (⟪v i, T i (v i)⟫_ℂ).re := by
  exact (Complex.reCLM.hasSum (lp.hasSum_inner v (hilbertSumEffect T hC hT v))).tsum_eq.symm

theorem hilbertSumEffect_nonneg (hPos : ∀ i v, 0 ≤ (⟪v, T i v⟫_ℂ).re) (v : lp H 2) :
    0 ≤ (⟪v, hilbertSumEffect T hC hT v⟫_ℂ).re := by
  rw [hilbertSumEffect_inner_re]
  exact tsum_nonneg (fun i ↦ hPos i (v i))

theorem hilbertSumEffect_partition {X : Type*} [Fintype X]
    (T : X → ∀ i, H i →L[ℂ] H i) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ x i, ‖T x i‖ ≤ C)
    (hOne : ∀ i, ∑ x, (T x i).toLinearMap = LinearMap.id) :
    (∑ x, (hilbertSumEffect (T x) hC (hT x)).toLinearMap) = LinearMap.id := by
  ext v i
  have h := congrArg (fun B : H i →ₗ[ℂ] H i ↦ B (v i)) (hOne i)
  simpa only [LinearMap.sum_apply, LinearMap.id_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.coe_coe, hilbertSumEffect_apply] using h

end
end BoseEinstein

import BoseEinstein.HalfPeriodDiagonal

/-!
# Monotonicity and integrability of heat diagonals

The positive-time labelled heat operators are contractions. Applied to
projected rows, this gives monotonicity of the diagonal densities.
-/

namespace BoseEinstein

open Filter MeasureTheory
open OAI.HardSphere
open scoped InnerProductSpace

noncomputable section

theorem labelledHeat_apply_contraction (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (f : ConfigurationL2 b) :
    ‖labelledHeat b v t ht f‖ ≤ ‖f‖ := by
  cases v with
  | hardSphere a => exact killedTransition_apply_contraction b.particles b.side a.val t f
  | bounded w =>
    let P := endpointPull b.particles b.side t 0
    let Q := endpointPull b.particles b.side t 1
    let A := softPathMultiplier b w t ht.le
    change ‖P.toContinuousLinearMap.adjoint (A (Q f))‖ ≤ ‖f‖
    have hP : ‖P.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact P.norm_toContinuousLinearMap_le
    calc
      _ ≤ ‖P.toContinuousLinearMap.adjoint‖ * ‖A (Q f)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖Q f‖ := mul_le_mul hP (softPathMultiplier_contraction b w t ht.le _) (norm_nonneg _) zero_le_one
      _ = _ := by rw [one_mul, Q.norm_map]

theorem heatDiagonalDensity_add_le_ae (b : Box) (v : Interaction) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      heatDiagonalDensity b v (s + t) X ≤ heatDiagonalDensity b v s X := by
  filter_upwards [projectedHeatKernelRow_add_ae b v hs ht] with X hX
  rw [heatDiagonalDensity_eq_norm_sq b v (add_pos hs ht) X, heatDiagonalDensity_eq_norm_sq b v hs X, hX]
  exact pow_le_pow_left₀ (norm_nonneg _) (labelledHeat_apply_contraction b v ht _) 2

theorem integrable_heatDiagonalDensity (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    Integrable (heatDiagonalDensity b v t) := by
  obtain ⟨C, hC, hB⟩ := symmetrizedHeatKernel_bounded b v ht
  let f (p : LabelledEndpoints b) := symmetrizedHeatKernel b v t p ^ 2
  have hf : Measurable f := (measurable_symmetrizedHeatKernel b v t).pow_const _
  have hi : Integrable f (EndpointVolume b) := by
    refine (integrable_const (C^2)).mono' hf.aestronglyMeasurable (Eventually.of_forall (fun p ↦ ?_))
    change ‖symmetrizedHeatKernel b v t p ^ 2‖ ≤ C^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (symmetrizedHeatKernel_nonneg b v t p) (hB p) 2
  exact hi.integral_prod_left.congr (Eventually.of_forall fun X ↦
    (heatDiagonalDensity_eq_integral_sq b v t X).symm)

end
end BoseEinstein

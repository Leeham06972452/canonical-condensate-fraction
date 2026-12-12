import BoseEinstein.LocalCubeGridLines

/-!
# A first-order Sobolev estimate on a cube
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The three-dimensional cube Sobolev estimate at derivative exponent one.
The finite interval contributes the mean-value term along each coordinate. -/
theorem lintegral_cube_sobolev_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (w : (Fin 3 → ℝ) → F) (hw : ContDiff ℝ 1 w) :
    let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun i ↦ Icc (o i) (o i + l))
    (∫⁻ x in Q, (ENNReal.ofReal ‖w x‖) ^ (3 / 2 : ℝ)) ≤
      (∫⁻ x in Q, ENNReal.ofReal (‖w x‖ / l + ‖fderiv ℝ w x‖)) ^ (3 / 2 : ℝ) := by
  classical
  let I (j : Fin 3) := Icc (o j) (o j + l)
  let μ (j : Fin 3) := (volume : Measure ℝ).restrict (I j)
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi I
  let F₀ (x : Fin 3 → ℝ) := ENNReal.ofReal ‖w x‖
  let G (x : Fin 3 → ℝ) := ‖w x‖ / l + ‖fderiv ℝ w x‖
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)
  have hQμ : (volume : Measure (Fin 3 → ℝ)).restrict Q = Measure.pi μ :=
    Measure.restrict_pi_pi (fun _ ↦ volume) I
  have hQae : ∀ᵐ x ∂Measure.pi μ, x ∈ Q := by
    rw [← hQμ]
    exact ae_restrict_mem hQ
  have hG : Continuous G := (hw.continuous.norm.div_const l).add
    ((hw.continuous_fderiv (by norm_num)).norm)
  have hG₀ (x : Fin 3 → ℝ) : 0 ≤ G x :=
    add_nonneg (div_nonneg (norm_nonneg _) hl.le) (norm_nonneg _)
  change (∫⁻ x in Q, F₀ x ^ (3 / 2 : ℝ)) ≤ (∫⁻ x in Q, ENNReal.ofReal (G x)) ^ (3 / 2 : ℝ)
  rw [hQμ]
  refine lintegral_threeHalves_le_of_coordinate_bounds μ F₀ (fun x ↦ ENNReal.ofReal (G x))
    (ENNReal.measurable_ofReal.comp hG.measurable) ?_
  filter_upwards [hQae] with x hx
  intro j
  let g (y : ℝ) := w (Function.update x j y)
  have hg : ContDiff ℝ 1 g := hw.comp (contDiff_update 1 x j)
  have hba : o j < o j + l := lt_add_of_pos_right _ hl
  have hArg : x j ∈ Icc (o j) (o j + l) := hx j (mem_univ j)
  have h := norm_le_interval_average_add_derivative hba hg hArg
  have hAt : g (x j) = w x := by simp [g]
  have hWidth : o j + l - o j = l := by ring
  rw [hAt, hWidth] at h
  have hD (y : ℝ) : ‖deriv g y‖ ≤ ‖fderiv ℝ w (Function.update x j y)‖ := by
    change ‖deriv (w ∘ Function.update x j) y‖ ≤ _
    rw [fderiv_comp_deriv _ (hw.differentiable one_ne_zero).differentiableAt
      (hasDerivAt_update x j y).differentiableAt]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [deriv_update, Pi.norm_single])
  have hGInt : Integrable (fun y ↦ G (Function.update x j y)) (μ j) :=
    (hG.comp (contDiff_update (𝕜 := ℝ) 1 x j).continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hWInt : Integrable (fun y ↦ ‖g y‖) (μ j) := hg.continuous.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hDerInt : Integrable (fun y ↦ ‖deriv g y‖) (μ j) :=
    (hg.continuous_deriv (by norm_num)).norm.continuousOn.integrableOn_compact isCompact_Icc
  have hLine : ‖w x‖ ≤ ∫ y, G (Function.update x j y) ∂μ j := by
    have hLin := integral_mono_ae ((hWInt.div_const l).add hDerInt) hGInt
      (Eventually.of_forall (fun y ↦ add_le_add le_rfl (hD y)))
    change (∫ y, ‖g y‖ / l + ‖deriv g y‖ ∂μ j) ≤ _ at hLin
    rw [integral_add (hWInt.div_const l) hDerInt, integral_div] at hLin
    exact h.trans hLin
  change ENNReal.ofReal ‖w x‖ ≤ ∫⁻ y, ENNReal.ofReal (G (Function.update x j y)) ∂μ j
  rw [← ofReal_integral_eq_lintegral_ofReal hGInt (Eventually.of_forall (fun y ↦ hG₀ (Function.update x j y)))]
  exact ENNReal.ofReal_le_ofReal hLine

end
end BoseEinstein

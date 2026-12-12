import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Grid-line estimates for local Sobolev bounds
-/

namespace BoseEinstein

open Filter MeasureTheory Set Function intervalIntegral
open scoped ENNReal

noncomputable section

/-- Diameter of a smooth function's image of an interval, bounded by the
integral of its derivative over that interval. -/
theorem norm_sub_le_interval_integral_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b s t : ℝ} {f : ℝ → F} (hf : ContDiff ℝ 1 f) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f t - f s‖ ≤ ∫ x in Icc a b, ‖deriv f x‖ := by
  have hC : Continuous (fun x ↦ ‖deriv f x‖) := (hf.continuous_deriv (by norm_num)).norm
  have hI : IntegrableOn (fun x ↦ ‖deriv f x‖) (Icc a b) := hC.continuousOn.integrableOn_compact isCompact_Icc
  have h (x y : ℝ) (hxy : x ≤ y) (hx : a ≤ x) (hy : y ≤ b) :
      ‖f y - f x‖ ≤ ∫ z in Icc a b, ‖deriv f z‖ := by
    have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hxy hf.continuous.continuousOn
      (hf.differentiable one_ne_zero).differentiableOn
      (Eventually.of_forall (fun z _ ↦ le_rfl : ∀ z, z ∈ Ioo x y → ‖deriv f z‖ ≤ ‖deriv f z‖))
      (hC.intervalIntegrable x y)
    rw [intervalIntegral.integral_of_le hxy] at hFTC
    exact hFTC.trans (setIntegral_mono_set hI (Eventually.of_forall (fun _ ↦ norm_nonneg _))
      (Eventually.of_forall (fun _ hz ↦ ⟨hx.trans hz.1.le, hz.2.trans hy⟩)))
  rcases le_total s t with hst | hts
  · exact h s t hst hs.1 ht.2
  · rw [norm_sub_rev]
    exact h t s hts ht.1 hs.2

/-- A function's value on an interval is bounded by its mean absolute
value plus the integral of its derivative. -/
theorem norm_le_interval_average_add_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b t : ℝ} {f : ℝ → F} (hab : a < b) (hf : ContDiff ℝ 1 f) (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ (∫ x in Icc a b, ‖f x‖) / (b - a) + ∫ x in Icc a b, ‖deriv f x‖ := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let D := ∫ x in Icc a b, ‖deriv f x‖
  let _ : IsFiniteMeasure μ := ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hV : μ.real univ = b - a := by
    change (volume.restrict (Icc a b) Set.univ).toReal = _
    rw [Measure.restrict_apply_univ, ← measureReal_def, Real.volume_real_Icc_of_le hab.le]
  have hI : Integrable (fun x ↦ ‖f x‖) μ := hf.continuous.norm.continuousOn.integrableOn_compact isCompact_Icc
  have h := integral_mono_ae (integrable_const (‖f t‖)) (hI.add (integrable_const D)) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hd := norm_sub_le_interval_integral_derivative hf hx ht
    have hTri : ‖f t‖ ≤ ‖f t - f x‖ + ‖f x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f t - f x) (f x)
    change ‖f t‖ ≤ ‖f x‖ + D
    exact hTri.trans (by linarith only [hd]))
  change (∫ _ : ℝ, ‖f t‖ ∂μ) ≤ (∫ x, ‖f x‖ + D ∂μ) at h
  rw [MeasureTheory.integral_add hI (integrable_const D), MeasureTheory.integral_const,
    MeasureTheory.integral_const, hV, smul_eq_mul, smul_eq_mul] at h
  change ‖f t‖ ≤ (∫ x, ‖f x‖ ∂μ) / (b - a) + D
  rw [show (∫ x, ‖f x‖ ∂μ) / (b - a) + D = ((∫ x, ‖f x‖ ∂μ) + (b - a) * D) / (b - a) by
    field_simp [sub_ne_zero.2 hab.ne']]
  apply (le_div_iff₀ (sub_pos.2 hab)).2
  have h' : ‖f t‖ * (b - a) ≤ (∫ x, ‖f x‖ ∂μ) + (b - a) * D := by
    simpa only [mul_comm ‖f t‖] using h
  exact h'

/-- The product-measure grid-line inequality in three dimensions. -/
theorem lintegral_threeHalves_le_of_coordinate_bounds
    (μ : Fin 3 → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (F G : (Fin 3 → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (hLine : ∀ᵐ x ∂Measure.pi μ, ∀ j, F x ≤ ∫⁻ y, G (Function.update x j y) ∂μ j) :
    (∫⁻ x, F x ^ (3 / 2 : ℝ) ∂Measure.pi μ) ≤ (∫⁻ x, G x ∂Measure.pi μ) ^ (3 / 2 : ℝ) := by
  have hp : Real.HolderConjugate (Fintype.card (Fin 3) : ℝ) (3 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff, Fintype.card_fin]
    norm_num
  have hGrid := lintegral_prod_lintegral_pow_le μ hp hG
  calc
    _ = ∫⁻ x, ∏ _ : Fin 3, F x ^ (1 / 2 : ℝ) ∂Measure.pi μ := by
      apply lintegral_congr
      intro x
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ ∫⁻ x, ∏ j : Fin 3, (∫⁻ y, G (Function.update x j y) ∂μ j) ^ (1 / 2 : ℝ) ∂Measure.pi μ := by
      apply lintegral_mono_ae
      filter_upwards [hLine] with x hx
      exact Finset.prod_le_prod (fun j _ ↦ ENNReal.rpow_le_rpow (hx j) (by norm_num))
    _ ≤ _ := by simpa only [Fintype.card_fin, Nat.cast_ofNat, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num] using hGrid

end
end BoseEinstein

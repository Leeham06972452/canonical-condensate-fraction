import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.IdealAnnulusPhysicalCellTrace
import BoseEinstein.LocalExchangeScreeningLoss
import BoseEinstein.PositionWeightedMass

/-!
# The configuration-dependent screening map on position waves

The screening amplitude multiplies each assignment by the product of its
retained and discarded factors. The resulting family is a genuine
Hilbert-space isometry even when every angle depends on every coordinate.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

variable {X α : Type*} [MeasurableSpace X] [Fintype α] [DecidableEq α] {μ : Measure X}

omit [DecidableEq α] in
private theorem measurable_screeningAmplitude (θ : α → X → ℝ) (hθ : ∀ a, Measurable (θ a))
    (s : α → Bool) : Measurable (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) := by
  unfold exchangeScreenAssignmentAmplitude
  refine Finset.measurable_prod _ (fun a _ ↦ ?_)
  cases h : s a
  · simpa only [h, Bool.false_eq_true, ite_false, Function.comp_def] using
      Real.continuous_cos.measurable.comp (hθ a)
  · simpa only [h, ite_true, Function.comp_def] using Real.continuous_sin.measurable.comp (hθ a)

private theorem screeningAmplitude_sq_le_one (θ : α → ℝ) (s : α → Bool) :
    exchangeScreenAssignmentAmplitude θ s ^ 2 ≤ 1 := by
  rw [← sum_exchangeScreenAssignmentAmplitude_sq θ]
  exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (exchangeScreenAssignmentAmplitude θ r)) (Finset.mem_univ s)

private theorem screeningAmplitude_memLp (θ : α → X → ℝ) (hθ : ∀ a, Measurable (θ a))
    (s : α → Bool) :
    MemLp (fun x ↦ (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s : ℂ)) ∞ μ := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_screeningAmplitude θ hθ s)).aestronglyMeasurable
    1 (.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    simpa only [sq_abs, one_pow] using screeningAmplitude_sq_le_one (fun a ↦ θ a x) s)

private def exchangeFillingScreeningMultiplier (θ : α → X → ℝ) (hθ : ∀ a, Measurable (θ a))
    (s : α → Bool) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  boundedRealMultiplication (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s)
    (screeningAmplitude_memLp θ hθ s)

/-- Route the input position wave into the retained and discarded
assignments without changing its Hilbert norm. -/
def exchangeFillingScreeningIsometry (θ : α → X → ℝ) (hθ : ∀ a, Measurable (θ a)) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] lp (fun _ : α → Bool ↦ Lp ℂ 2 μ) 2 where
  toLinearMap :=
    { toFun := fun u ↦ ⟨fun s ↦ exchangeFillingScreeningMultiplier θ hθ s u, Memℓp.all _⟩
      map_add' := by
        intro u w
        apply lp.ext
        funext s
        exact map_add (exchangeFillingScreeningMultiplier θ hθ s) u w
      map_smul' := by
        intro c u
        apply lp.ext
        funext s
        exact map_smul (exchangeFillingScreeningMultiplier θ hθ s) c u }
  norm_map' := by
    classical
    intro u
    let U : lp (fun _ : α → Bool ↦ Lp ℂ 2 μ) 2 :=
      ⟨fun s ↦ exchangeFillingScreeningMultiplier θ hθ s u, Memℓp.all _⟩
    change ‖U‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hNorm := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) U
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at hNorm
    rw [hNorm]
    have hIntegrable (s : α → Bool) :
        Integrable (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s ^ 2 * ‖u x‖ ^ 2) μ :=
      integrable_weighted_norm_sq _ ((measurable_screeningAmplitude θ hθ s).pow_const 2)
        (fun _ ↦ sq_nonneg _) (fun x ↦ screeningAmplitude_sq_le_one (fun a ↦ θ a x) s) u
    calc
      _ = ∑ s : α → Bool, ∫ x,
          exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s ^ 2 * ‖u x‖ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun s _ ↦ norm_sq_boundedRealMultiplication_eq_integral
          (fun x ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s) (screeningAmplitude_memLp θ hθ s) u
      _ = ∫ x, ‖u x‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum _ (fun s _ ↦ hIntegrable s)]
        simp only [← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_sq, one_mul]
      _ = _ := by
        have h := norm_toLp_complex_sq (Lp.memLp u)
        rw [Lp.toLp_coeFn] at h
        exact h.symm

/-- At a configuration the routed wave is exactly the original wave
multiplied by its retained and discarded amplitude. -/
theorem exchangeFillingScreeningIsometry_ae (θ : α → X → ℝ) (hθ : ∀ a, Measurable (θ a))
    (u : Lp ℂ 2 μ) (s : α → Bool) :
    exchangeFillingScreeningIsometry θ hθ u s =ᵐ[μ]
      fun x ↦ (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) s : ℂ) * u x :=
  boundedRealMultiplication_ae _ (screeningAmplitude_memLp θ hθ s) u

end
end BoseEinstein

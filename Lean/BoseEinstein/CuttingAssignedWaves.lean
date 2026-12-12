import BoseEinstein.CuttingMultipliers
import BoseEinstein.CuttingSeamCutoff

/-!
# Applying the cut to a labelled many-particle wave

Each label assignment gives a wave with the appropriate interior or
collar factor. Their squared norms sum to the original squared norm.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- A labelled wave after choosing an output for every one-body cutoff. -/
def cuttingAssignedWave (b : Box) (θ : Torus b.side → ℝ)
    (s : Fin b.particles → Bool) (ψ : Configuration b → ℂ) (X : Configuration b) : ℂ :=
  (∏ i, if s i then (Real.sin (θ (X i)) : ℂ) else (Real.cos (θ (X i)) : ℂ)) * ψ X

theorem cuttingAssignedWave_norm_sq (b : Box) (θ : Torus b.side → ℝ)
    (s : Fin b.particles → Bool) (ψ : Configuration b → ℂ) (X : Configuration b) :
    ‖cuttingAssignedWave b θ s ψ X‖ ^ 2 =
      cuttingLabelProbability (fun i ↦ Real.sin (θ (X i)) ^ 2) s * ‖ψ X‖ ^ 2 := by
  unfold cuttingAssignedWave cuttingLabelProbability
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases hs : s i with
  | true => simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  | false =>
    simp only [Bool.false_eq_true, ite_false, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (θ (X i))]

theorem sum_cuttingAssignedWave_norm_sq (b : Box) (θ : Torus b.side → ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    (∑ s : Fin b.particles → Bool, ‖cuttingAssignedWave b θ s ψ X‖ ^ 2) = ‖ψ X‖ ^ 2 := by
  simp_rw [cuttingAssignedWave_norm_sq, ← Finset.sum_mul, sum_cuttingLabelProbability, one_mul]

theorem cuttingAssignedWave_norm_sq_le (b : Box) (θ : Torus b.side → ℝ)
    (ψ : Configuration b → ℂ) (X : Configuration b) (s : Fin b.particles → Bool) :
    ‖cuttingAssignedWave b θ s ψ X‖ ^ 2 ≤ ‖ψ X‖ ^ 2 := by
  rw [cuttingAssignedWave_norm_sq]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply Finset.prod_le_one₀
  · intro i _
    split <;> first | exact sq_nonneg _ | linarith [Real.sin_sq_add_cos_sq (θ (X i)), sq_nonneg (Real.cos (θ (X i)))]
  · intro i _
    split <;> linarith [Real.sin_sq_add_cos_sq (θ (X i)), sq_nonneg (Real.sin (θ (X i))),
      sq_nonneg (Real.cos (θ (X i)))]

theorem sum_integral_cuttingAssignedWave_norm_sq (b : Box) (μ : Measure (Configuration b))
    {θ : Torus b.side → ℝ} (hθ : Measurable θ) {ψ : Configuration b → ℂ}
    (hψ : AEStronglyMeasurable ψ μ) (hI : Integrable (fun X ↦ ‖ψ X‖ ^ 2) μ) :
    (∑ s : Fin b.particles → Bool, ∫ X, ‖cuttingAssignedWave b θ s ψ X‖ ^ 2 ∂μ) =
      ∫ X, ‖ψ X‖ ^ 2 ∂μ := by
  have hFac (s : Fin b.particles → Bool) (i : Fin b.particles) :
      Measurable (fun X : Configuration b ↦
        if s i then (Real.sin (θ (X i)) : ℂ) else (Real.cos (θ (X i)) : ℂ)) := by
    have hE : Measurable (fun X : Configuration b ↦ X i) := measurable_pi_apply i
    have h : Measurable (fun X : Configuration b ↦ θ (X i)) := hθ.comp hE
    cases s i with
    | true => exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp h)
    | false => exact Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp h)
  have hWave (s : Fin b.particles → Bool) : AEStronglyMeasurable (cuttingAssignedWave b θ s ψ) μ :=
    (Finset.measurable_prod _ (fun i _ ↦ hFac s i)).aestronglyMeasurable.mul hψ
  have hSq (s : Fin b.particles → Bool) : Integrable (fun X ↦ ‖cuttingAssignedWave b θ s ψ X‖ ^ 2) μ :=
    hI.mono' ((hWave s).norm.pow _) (Filter.Eventually.of_forall (fun X ↦
      (Real.norm_of_nonneg (sq_nonneg ‖cuttingAssignedWave b θ s ψ X‖)).le.trans
        (cuttingAssignedWave_norm_sq_le b θ ψ X s)))
  calc
    _ = ∫ X, ∑ s : Fin b.particles → Bool, ‖cuttingAssignedWave b θ s ψ X‖ ^ 2 ∂μ :=
      (integral_finsetSum _ (fun s _ ↦ hSq s)).symm
    _ = _ := by simp_rw [sum_cuttingAssignedWave_norm_sq]

/-- A label assigned to the discarded output lies in the seam collar
on the support of its cut wave. -/
theorem cuttingAssignedWave_off_collar_eq_zero (b : Box) {w : ℝ} (hw : 0 < w)
    (s : Fin b.particles → Bool) (ψ : Configuration b → ℂ) (i : Fin b.particles)
    (hi : s i = false) (X : Configuration b) (hX : X i ∉ cuttingSeamCollar b.side w) :
    cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ X = 0 := by
  unfold cuttingAssignedWave
  have hZ : (if s i then (Real.sin (cuttingSeamAngle b.side w (X i)) : ℂ)
      else (Real.cos (cuttingSeamAngle b.side w (X i)) : ℂ)) = 0 := by
    simp only [hi, Bool.false_eq_true, ite_false, cuttingSeamAngle_cos_eq_zero_off_collar b.side hw _ hX,
      Complex.ofReal_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hZ, zero_mul]

end
end BoseEinstein

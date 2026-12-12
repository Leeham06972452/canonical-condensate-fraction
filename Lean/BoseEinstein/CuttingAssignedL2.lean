import BoseEinstein.CuttingAssignedWaves
import BoseEinstein.CuttingPairForm

/-!
# The one-body cut applied to many-particle L² waves
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

private def cuttingSeamFactor (b : Box) (w : ℝ) (s : Fin b.particles → Bool)
    (X : Configuration b) : ℂ :=
  ∏ i, if s i then (Real.sin (cuttingSeamAngle b.side w (X i)) : ℂ)
    else (Real.cos (cuttingSeamAngle b.side w (X i)) : ℂ)

private theorem measurable_cuttingSeamFactor (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool) :
    Measurable (cuttingSeamFactor b w s) := by
  unfold cuttingSeamFactor
  refine Finset.measurable_prod _ (fun i _ ↦ ?_)
  have h : Measurable (fun X : Configuration b ↦ cuttingSeamAngle b.side w (X i)) :=
    (continuous_cuttingSeamAngle b.side hw).measurable.comp
      (measurable_pi_apply i : Measurable (fun X : Configuration b ↦ X i))
  cases s i
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp h)
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp h)

private theorem conj_cuttingSeamFactor (b : Box) (w : ℝ) (s : Fin b.particles → Bool)
    (X : Configuration b) : conj (cuttingSeamFactor b w s X) = cuttingSeamFactor b w s X := by
  unfold cuttingSeamFactor
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> exact Complex.conj_ofReal _

private theorem norm_cuttingSeamFactor_le (b : Box) (w : ℝ) (s : Fin b.particles → Bool)
    (X : Configuration b) : ‖cuttingSeamFactor b w s X‖ ≤ 1 := by
  have h := cuttingAssignedWave_norm_sq_le b (cuttingSeamAngle b.side w) (fun _ ↦ (1 : ℂ)) X s
  change ‖cuttingSeamFactor b w s X * (1 : ℂ)‖ ^ 2 ≤ ‖(1 : ℂ)‖ ^ 2 at h
  rw [mul_one, norm_one, one_pow] at h
  nlinarith [norm_nonneg (cuttingSeamFactor b w s X)]

private theorem memLp_cuttingAssignedL2 (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) :
    MemLp (cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ) 2 (volume : Measure (Configuration b)) := by
  have hCut : MemLp (cuttingSeamFactor b w s) ∞ (volume : Measure (Configuration b)) :=
    memLp_top_of_bound (measurable_cuttingSeamFactor b hw s).aestronglyMeasurable 1
      (Eventually.of_forall (norm_cuttingSeamFactor_le b w s))
  change MemLp (cuttingSeamFactor b w s * ⇑ψ) 2 (volume : Measure (Configuration b))
  exact hCut.mul (Lp.memLp ψ)

private def cuttingAssignedL2Value (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) : ConfigurationL2 b :=
  (memLp_cuttingAssignedL2 b hw s ψ).toLp (cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ)

private theorem cuttingAssignedL2Value_ae (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) :
    cuttingAssignedL2Value b hw s ψ =ᵐ[volume] fun X ↦ cuttingSeamFactor b w s X * ψ X :=
  (memLp_cuttingAssignedL2 b hw s ψ).coeFn_toLp

private theorem norm_cuttingAssignedL2Value_sq (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) :
    ‖cuttingAssignedL2Value b hw s ψ‖ ^ 2 = ∫ X, ‖cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ X‖ ^ 2 :=
  norm_toLp_complex_sq (memLp_cuttingAssignedL2 b hw s ψ)

private theorem norm_cuttingAssignedL2Value_le (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) : ‖cuttingAssignedL2Value b hw s ψ‖ ≤ ‖ψ‖ := by
  have hSq := norm_toLp_complex_sq (Lp.memLp ψ)
  rw [Lp.toLp_coeFn] at hSq
  have h : ‖cuttingAssignedL2Value b hw s ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_cuttingAssignedL2Value_sq, hSq]
    exact integral_mono
      ((memLp_cuttingAssignedL2 b hw s ψ).integrable_norm_pow (by norm_num))
      ((Lp.memLp ψ).integrable_norm_pow (by norm_num))
      (fun X ↦ cuttingAssignedWave_norm_sq_le b (cuttingSeamAngle b.side w) ψ X s)
  nlinarith [norm_nonneg (cuttingAssignedL2Value b hw s ψ), norm_nonneg ψ]

/-- Multiplication by the product of the assigned one-body cutoff
factors, acting on the entire labelled wave Hilbert space. -/
def cuttingAssignedOperator (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b := by
  let C := cuttingAssignedL2Value b hw s
  let L : ConfigurationL2 b →ₗ[ℂ] ConfigurationL2 b := {
    toFun := C
    map_add' := by
      intro u v
      apply Lp.ext
      have hA := Lp.coeFn_add (C u) (C v)
      filter_upwards [cuttingAssignedL2Value_ae b hw s (u + v), cuttingAssignedL2Value_ae b hw s u,
        cuttingAssignedL2Value_ae b hw s v, Lp.coeFn_add u v, hA] with X h₀ h₁ h₂ h₃ h₄
      change C (u + v) X = (C u + C v) X
      change C u X = _ at h₁
      change C v X = _ at h₂
      rw [h₀, h₃, h₄]
      simp only [Pi.add_apply, h₁, h₂, mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      have hS := Lp.coeFn_smul c (C u)
      filter_upwards [cuttingAssignedL2Value_ae b hw s (c • u), cuttingAssignedL2Value_ae b hw s u,
        Lp.coeFn_smul c u, hS] with X h₀ h₁ h₂ h₃
      change C (c • u) X = (c • C u) X
      change C u X = _ at h₁
      rw [h₀, h₂, h₃]
      simp only [Pi.smul_apply, h₁, smul_eq_mul]
      ring }
  exact L.mkContinuous 1 (fun ψ ↦ (one_mul ‖ψ‖).symm ▸ norm_cuttingAssignedL2Value_le b hw s ψ)

theorem cuttingAssignedOperator_ae (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) :
    cuttingAssignedOperator b hw s ψ =ᵐ[volume] cuttingAssignedWave b (cuttingSeamAngle b.side w) s ψ :=
  cuttingAssignedL2Value_ae b hw s ψ

theorem norm_cuttingAssignedOperator_le (b : Box) {w : ℝ} (hw : 0 < w) (s : Fin b.particles → Bool)
    (ψ : ConfigurationL2 b) : ‖cuttingAssignedOperator b hw s ψ‖ ≤ ‖ψ‖ :=
  norm_cuttingAssignedL2Value_le b hw s ψ

theorem sum_norm_sq_cuttingAssignedOperator (b : Box) {w : ℝ} (hw : 0 < w) (ψ : ConfigurationL2 b) :
    (∑ s : Fin b.particles → Bool, ‖cuttingAssignedOperator b hw s ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  have hSq := norm_toLp_complex_sq (Lp.memLp ψ)
  rw [Lp.toLp_coeFn] at hSq
  change (∑ s : Fin b.particles → Bool, ‖cuttingAssignedL2Value b hw s ψ‖ ^ 2) = ‖ψ‖ ^ 2
  rw [hSq]
  simp_rw [norm_cuttingAssignedL2Value_sq]
  exact sum_integral_cuttingAssignedWave_norm_sq b volume
    (continuous_cuttingSeamAngle b.side hw).measurable (Lp.memLp ψ).aestronglyMeasurable
    ((Lp.memLp ψ).integrable_norm_pow (by norm_num))

theorem inner_cuttingAssignedOperator_left (b : Box) {w : ℝ} (hw : 0 < w)
    (s : Fin b.particles → Bool) (u v : ConfigurationL2 b) :
    ⟪cuttingAssignedOperator b hw s u, v⟫_ℂ = ⟪u, cuttingAssignedOperator b hw s v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cuttingAssignedL2Value_ae b hw s u, cuttingAssignedL2Value_ae b hw s v] with X hU hV
  change ⟪cuttingAssignedL2Value b hw s u X, v X⟫_ℂ = ⟪u X, cuttingAssignedL2Value b hw s v X⟫_ℂ
  rw [hU, hV]
  simp only [RCLike.inner_apply, map_mul, conj_cuttingSeamFactor]
  ring

end
end BoseEinstein
